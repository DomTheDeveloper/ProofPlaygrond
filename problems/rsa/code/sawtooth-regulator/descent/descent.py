"""Targeted norm relations in a fixed real quadratic field, using integer arithmetic."""
from dataclasses import asdict, dataclass
from math import gcd, isqrt, prod


def small_primes(b):
    sieve = bytearray(b"\1") * (b + 1)
    for p in range(2, isqrt(b) + 1):
        if sieve[p]:
            sieve[p*p:b+1:p] = bytes(len(range(p*p, b+1, p)))
    return [i for i in range(2, b+1) if sieve[i]]


def rough_part(value, base_product):
    common = gcd(value, base_product)
    while common > 1:
        value //= common
        common = gcd(value, common)
    return value


@dataclass(frozen=True)
class Edge:
    parent: int
    parent_root: int
    index: int
    sign: int
    small: int
    child: int
    child_root: int
    x_mod_n: int


@dataclass(frozen=True)
class OffsetEdge(Edge):
    offset: int


class Field:
    def __init__(self, n, multiplier, bound):
        self.n = n
        self.d = multiplier*n
        self.root = isqrt(self.d)
        if self.d <= 1 or self.root**2 == self.d or gcd(n, multiplier) != 1:
            raise ValueError("coprime multiplier and nonsquare positive radicand required")
        self.primes = small_primes(bound)
        self.base = prod(self.primes)
        self.proposals = 0
        self.direct_factor = None
        common = gcd(n, self.base)
        if common != 1:
            raise ValueError("an input factor is already in the factor base")

    def edges(self, parent, root, limit):
        if parent < 1 or (root*root - self.d) % parent:
            raise ValueError("inconsistent ideal root")
        p, q = -(root % parent), parent
        previous_y, y = 1, 0
        seen = set()
        for index in range(limit):
            if (p, q) in seen:
                return
            seen.add((p,q))
            a = (self.root+p)//q
            p = a*q-p
            q, remainder = divmod(self.d-p*p, q)
            if remainder or q <= 0:
                raise ArithmeticError("invalid complete quotient")
            previous_y, y = y, (a*y+previous_y) % self.n
            x = (p*y+q*previous_y) % self.n
            sign = -1 if index%2 == 0 else 1
            self.proposals += 1
            if (x*x-sign*parent*q) % self.n:
                raise ArithmeticError("norm identity failed")
            shared = gcd(q, self.n)
            if 1 < shared < self.n:
                self.direct_factor = shared
            child = rough_part(q, self.base)
            if gcd(parent,child) != 1 or shared != 1:
                continue
            yield Edge(parent, root, index, sign, q//child, child, p % child, x)

    def offset_edges(self, parent, root, limit, offsets):
        """Use primitive combinations of adjacent convergents of the target lattice."""
        if (root*root-self.d) % parent:
            raise ValueError("inconsistent input root")
        p, q = -(root % parent), parent
        previous_y, y, last_x = 1, 0, parent % self.n
        seen = set()
        for index in range(limit):
            if (p,q) in seen:
                return
            seen.add((p,q))
            old_q = q
            a = (self.root+p)//q
            p = a*q-p
            q, remainder = divmod(self.d-p*p, old_q)
            if remainder or q <= 0:
                raise ArithmeticError("invalid complete quotient")
            previous_y, y = y, (a*y+previous_y) % self.n
            x = (p*y+q*previous_y) % self.n
            for k in offsets:
                value = q-2*k*p-k*k*old_q
                if value == 0:
                    raise ArithmeticError("zero norm")
                norm_sign = (1 if index%2 else -1)*(1 if value>0 else -1)
                value = abs(value)
                x_offset = (x+k*last_x) % self.n
                self.proposals += 1
                if (x_offset*x_offset-norm_sign*parent*value) % self.n:
                    raise ArithmeticError("offset norm identity failed")
                shared = gcd(value,self.n)
                if 1 < shared < self.n:
                    self.direct_factor = shared
                child = rough_part(value,self.base)
                if shared == 1 and gcd(child,parent) == 1:
                    yield OffsetEdge(parent,root,index,norm_sign,value//child,child,
                                     (p+k*old_q) % child,x_offset,k)
            last_x = x


class Relations:
    """Cancel target cofactors exactly and verify each resulting modular square."""
    def __init__(self, field):
        self.field = field
        self.basis = {}
        self.seen = set()
        self.raw = self.unique = self.trivial = 0
        self.chains = []
        self.certificate = None

    def submit(self, chain, second=()):
        n, primes = self.field.n, self.field.primes
        common_child = chain[-1].child
        if second:
            if second[-1].child != common_child or ((chain[-1].child_root-second[-1].child_root)%common_child
                    and (chain[-1].child_root+second[-1].child_root)%common_child):
                raise ValueError("unmatched cofactor or root")
        elif common_child != 1:
            raise ValueError("unterminated single path")
        z, small, sign = 1, 1, 1
        paths = [chain,second] if second else [chain]
        for path in paths:
            if path[0].parent != 1:
                raise ValueError("missing root row")
            for i, e in enumerate(path):
                if i and (e.parent,e.parent_root) != (path[i-1].child,path[i-1].child_root):
                    raise ValueError("broken target linkage")
                z = z*e.x_mod_n*pow(e.parent,-1,n) % n
                small *= e.small
                sign *= e.sign
        if second:
            z = z*pow(common_child,-1,n)%n
        if (z*z-sign*small)%n:
            raise ArithmeticError("incorrect cofactor cancellation")
        mask = int(sign<0)
        root = 1
        for i,p in enumerate(primes,1):
            if small == 1:
                break
            e = 0
            while small%p == 0:
                small //= p
                e += 1
            if e%2:
                mask |= 1<<i
            root = root*pow(p,e//2,n)%n
        if small != 1:
            raise ArithmeticError("small cofactor exceeds the base")
        z = z*pow(root,-1,n)%n
        self.raw += 1
        signature = mask,min(z,n-z)
        if signature in self.seen:
            return
        self.seen.add(signature)
        combination = 1<<self.unique
        self.unique += 1
        self.chains.append(paths)
        while mask:
            pivot = mask.bit_length()-1
            if pivot not in self.basis:
                self.basis[pivot] = mask,z,combination
                return
            other, other_z, source = self.basis[pivot]
            overlap = (mask & other) >> 1
            divisor = 1
            while overlap:
                bit = overlap & -overlap
                divisor *= primes[bit.bit_length()-1]
                overlap ^= bit
            z = z*other_z*pow(divisor,-1,n)%n
            mask ^= other
            combination ^= source
        if z*z % n != 1:
            raise ArithmeticError("dependency fails the final square check")
        factor = gcd(z-1,n)
        if 1 < factor < n:
            if self.certificate is None:
                selected = [[[asdict(e) for e in path] for path in paths] for i,paths in enumerate(self.chains)
                            if combination & (1<<i)]
                self.certificate = dict(square_root=z, factor=factor, other=n//factor,
                                        contributing_chains=selected)
        else:
            self.trivial += 1


def experiment(n, bound, seeds, stride, budget, levels, *, multiplier=1, joined=False,
               return_basis=False, offsets=()):
    field = Field(n,multiplier,bound)
    rel = Relations(field)
    top = []
    for edge in field.edges(1,0,seeds*stride*4+100):
        if edge.index >= 5+stride*len(top) and edge.child>1:
            top.append(edge)
            if len(top)==seeds:
                break
    paths = []
    reservoir = {}
    usage = {}
    joins = 0
    def label(e):
        return e.child, min(e.child_root, (-e.child_root)%e.child)
    for start in top:
        reservoir.setdefault(label(start), [start])
    for start in top:
        chain = [start]
        sizes = [start.child.bit_length()]
        stage_minima = []
        for _ in range(levels):
            parent, root = chain[-1].child, chain[-1].child_root
            best = None
            closed = 0
            target_joins = 0
            candidates = (field.offset_edges(parent,root,budget,offsets) if offsets
                          else field.edges(parent,root,budget))
            for candidate in candidates:
                if candidate.child == 1:
                    # Use paths with at least two inherited targets. An inverse
                    # relation still has to pass the modular dependency check.
                    if len(chain)>=2 and closed<8:
                        rel.submit(chain+[candidate])
                        closed += 1
                    continue
                if candidate.child >= parent:
                    continue
                if joined:
                    key = label(candidate)
                    old = reservoir.get(key)
                    if old is None:
                        reservoir[key] = chain+[candidate]
                    elif old[0] != start and target_joins<16:
                        rel.submit(chain+[candidate], old)
                        target_joins += 1
                        joins += 1
                    score = (usage.get(key,0), candidate.child)
                else:
                    score = (0,candidate.child)
                if best is None or score<best[0]:
                    best = (score,candidate)
            if best is None:
                break
            best = best[1]
            if joined:
                key = label(best)
                usage[key] = usage.get(key,0)+1
            chain.append(best)
            sizes.append(best.child.bit_length())
            stage_minima.append(best.index)
        paths.append(dict(bits=sizes,accepted_indices=stage_minima,root_index=start.index,
                          edges=[asdict(e) for e in chain]))
    result = dict(n=str(n), multiplier=multiplier, bits=n.bit_length(), bound=bound,
                seeds=len(top), seed_spacing=stride, per_target_budget=budget, levels=levels,
                proposals=field.proposals, closed_submissions=rel.raw,
                joined=joined, joins=joins, retained_labels=len(reservoir),
                distinct_modular_rows=rel.unique, parity_rank=len(rel.basis),
                trivial_dependencies=rel.trivial, direct_factor=field.direct_factor,
                certificate=rel.certificate, paths=paths)
    if return_basis:
        result["squareclass_basis"] = [[m,z] for m,z,_ in rel.basis.values()]
    if offsets:
        result["offsets"] = list(offsets)
    return result
