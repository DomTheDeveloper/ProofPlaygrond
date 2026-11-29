"""One-pass recovery of a semiprime from an exact binary multiplication network.

The solver receives N alone. The network topology is public and depends only
on operand widths. NumPy is used for dense tables. Runtime grows exponentially
with the width of the chosen contraction order.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import isqrt
import argparse
import numpy as np


@dataclass
class Gate:
    kind: str
    axes: tuple
    data: object = None
    children: tuple = ()
    marked: bool = False


class Multiplier:
    """Compile a schoolbook multiplier with local AND and full-adder tables."""

    def __init__(self, short: int, long: int):
        self.short, self.long = short, long
        self.graph = []
        self.nvar = 0
        self.markers = {}
        u = [None] + [self.var() for _ in range(1, short)]
        v = [None] + [self.var() for _ in range(1, long)]
        columns = [[] for _ in range(short + long + 1)]
        for i in range(1, short):
            self.markers[i] = self.leaf((u[i],), None, "marker", True)
            columns[i].append(u[i])
        for j in range(1, long):
            columns[j].append(v[j])
        for i in range(1, short):
            for j in range(1, long):
                out = self.var()
                self.relation((u[i], v[j], out), lambda a,b,c: a*b == c)
                columns[i+j].append(out)
        for k in range(1, len(columns)):
            terms = columns[k]
            while len(terms) > 3:
                a, b, c = terms[:3]
                del terms[:3]
                s, carry = self.var(), self.var()
                self.relation((a,b,c,s,carry), lambda a,b,c,s,t: a+b+c == s+2*t)
                terms.append(s)
                columns[k+1].append(carry)
            if len(terms) >= 2:
                carry = self.var()
                columns[k+1].append(carry)
                self.output(tuple(terms)+(carry,), k, True)
            else:
                self.output(tuple(terms), k, False)
        self.compile_order()

    def var(self):
        v = self.nvar
        self.nvar += 1
        return v

    def leaf(self, axes, data, kind="fixed", marked=False):
        self.graph.append(Gate(kind, axes, data, marked=marked))
        return len(self.graph)-1

    @staticmethod
    def table(axes, pred):
        values = [int(pred(*state)) for state in product((0,1), repeat=len(axes))]
        arr = np.array(values, dtype=np.uint8).reshape((2,)*len(axes))
        return arr.transpose(np.argsort(axes).tolist())

    def relation(self, axes, pred):
        self.leaf(tuple(sorted(axes)), self.table(axes, pred))

    def output(self, axes, col, carry):
        def relation(bit):
            def matches(*state):
                return sum(state[:-1]) == bit+2*state[-1] if carry else sum(state) == bit
            return self.table(axes, matches)
        self.leaf(tuple(sorted(axes)), (col, relation(0), relation(1)), "evidence")

    def op(self, kind, a, b=None, axis=None):
        A = self.graph[a]
        if kind == "sum":
            k = A.axes.index(axis)
            axes = tuple(x for x in A.axes if x != axis)
            node = Gate(kind, axes, k, (a,), A.marked)
        else:
            B = self.graph[b]
            axes = tuple(sorted(set(A.axes) | set(B.axes)))
            def missing(S):
                return tuple(i for i, v in enumerate(axes) if v not in S)
            node = Gate(kind, axes, (missing(A.axes), missing(B.axes)), (a,b), A.marked or B.marked)
        self.graph.append(node)
        return len(self.graph)-1

    def compile_order(self):
        live = list(range(len(self.graph)))
        for _ in range(self.nvar):
            scopes = [set(self.graph[i].axes) for i in live]
            vertices = set().union(*scopes)
            bucket = {v: set().union(*(s for s in scopes if v in s)) for v in vertices}
            var = min(vertices, key=lambda v: (len(bucket[v]), v))
            terms = [i for i in live if var in self.graph[i].axes]
            live = [i for i in live if var not in self.graph[i].axes]
            while len(terms) > 1:
                ia, ib = min(((i,j) for i in range(len(terms)) for j in range(i+1,len(terms))),
                             key=lambda ij: len(set(self.graph[terms[ij[0]]].axes) |
                                                set(self.graph[terms[ij[1]]].axes)))
                b = terms.pop(ib)
                a = terms.pop(ia)
                terms.append(self.op("mul", a, b))
            live.append(self.op("sum", terms[0], axis=var))
        while len(live) > 1:
            live.append(self.op("mul", live.pop(), live.pop()))
        self.root = live[0]
        self.width = max((len(g.axes) for g in self.graph), default=0)

    def execute(self, N, ring, marker, pinned=None, reverse=False):
        """Evaluate and optionally return all first-operand bit marginals."""
        fixed = {} if pinned is None else {self.graph[self.markers[i]].axes[0]:val
                                           for i,val in pinned.items()}
        values, adjoints = [], {}
        operations = 0
        marker_index = {node:i for i,node in self.markers.items()}
        for node, gate in enumerate(self.graph):
            if gate.kind == "mul":
                a,b = gate.children
                ma,mb = gate.data
                val = ring.reduce(np.expand_dims(values[a],ma)*np.expand_dims(values[b],mb))
                operations += val.size
            elif gate.kind == "sum":
                old = values[gate.children[0]]
                val = ring.sum(old, gate.data)
                operations += old.size-val.size
            else:
                if gate.kind == "marker":
                    val = np.asarray((1, marker(marker_index[node])), dtype=ring.dtype)
                elif gate.kind == "evidence":
                    col, off, on = gate.data
                    val = (on if (N >> col)&1 else off).astype(ring.dtype, copy=False)
                else:
                    val = gate.data.astype(ring.dtype, copy=False)
                if fixed and gate.axes:
                    key = tuple(slice(fixed[v],fixed[v]+1) if v in fixed else slice(None)
                                for v in gate.axes)
                    val = val[key]
            values.append(val)
        total = int(values[self.root])
        if not reverse:
            return total, {}, operations
        adjoints[self.root] = np.asarray(1, dtype=ring.dtype)
        for node in range(len(self.graph)-1,-1,-1):
            gate = self.graph[node]
            if node not in adjoints or not gate.children:
                continue
            grad = adjoints.pop(node)
            for pos, child in enumerate(gate.children):
                if not self.graph[child].marked:
                    continue
                if gate.kind == "sum":
                    back = np.broadcast_to(np.expand_dims(grad,gate.data),values[child].shape)
                else:
                    other = gate.children[1-pos]
                    mult = ring.reduce(grad*np.expand_dims(values[other],gate.data[1-pos]))
                    operations += mult.size
                    axes = gate.data[pos]
                    back = ring.sum(mult,axes) if axes else mult
                    operations += mult.size-back.size
                if child in adjoints:
                    back = ring.reduce(adjoints[child]+back)
                    operations += back.size
                adjoints[child] = back
        marginals = {i:int(adjoints[node][1]) for i,node in self.markers.items()}
        return total, marginals, operations


    def witness(self, N):
        """OR-AND variable elimination. Store the feasible zero-branch for traceback."""
        values, choices = {}, []
        work = 0
        for i,g in enumerate(self.graph):
            if g.kind == "mul":
                a,b = g.children
                left = np.expand_dims(values.pop(a),g.data[0])
                right = np.expand_dims(values.pop(b),g.data[1])
                val = np.logical_and(left,right)
                work += val.size
            elif g.kind == "sum":
                child = g.children[0]
                before = values.pop(child)
                bit = self.graph[child].axes[g.data]
                low,high = np.moveaxis(before,g.data,0)
                val = np.logical_or(low,high)
                work += val.size
                choices.append((bit,g.axes,low.copy()))
            elif g.kind == "evidence":
                k,lo,hi = g.data
                val = (hi if (N>>k)&1 else lo).astype(bool,copy=False)
            elif g.kind == "fixed":
                val = g.data.astype(bool,copy=False)
            else:
                val = np.ones(2,dtype=bool)
            values[i] = val
        if not values[self.root]:
            raise ValueError("no nontrivial factor")
        witness = {}
        for bit,axes,low in reversed(choices):
            coords = tuple(witness[v] for v in axes)
            witness[bit] = int(not low[coords])
        d=1+sum((1<<i)*witness[self.graph[n].axes[0]] for i,n in self.markers.items())
        return decode(N,1,d),work,1


class Ring:
    def __init__(self, modulus):
        self.modulus = modulus
        self.power_two = modulus & (modulus-1) == 0
        if self.power_two and modulus <= 2**64:
            self.dtype = np.uint64
        elif modulus < 2**32:
            self.dtype = np.uint64 if modulus>255 else np.uint16
        else:
            self.dtype = object

    def reduce(self,x):
        if self.power_two and self.dtype == np.uint64:
            if self.modulus == 2**64:
                return np.asarray(x)
            return np.bitwise_and(x, np.uint64(self.modulus-1))
        return np.asarray(x % self.modulus, dtype=self.dtype)

    def sum(self, x, axes):
        # Reduce one binary axis at a time. This also bounds intermediate sums.
        if isinstance(axes,int):
            axes = (axes,)
        for axis in sorted(axes, reverse=True):
            x = self.reduce(x.sum(axis=axis, dtype=self.dtype))
        return x


@lru_cache(maxsize=12)
def multiplier(short, long):
    return Multiplier(short,long)


def decode(N, count, s):
    if count == 1:
        p = s
    elif count == 2:
        delta = s*s-4*N
        if delta < 0:
            raise ValueError("inconsistent factor sum")
        root = isqrt(delta)
        if root*root != delta or (s-root)%2:
            raise ValueError("inconsistent factor sum")
        p = (s-root)//2
    else:
        raise ValueError("input must be a semiprime")
    if p < 2 or p >= N or N%p:
        raise ValueError("factor verification failed")
    return tuple(sorted((p,N//p)))


def solve(N, method="packed", table_limit=1<<21, odd_base=False):
    """Return the two factors, evaluated scalar operations and number of forward passes.
    The input promise is that N is a semiprime. The table limit bounds an individual
    tensor's number of entries; callers can choose their own memory budget.
    """
    if N < 4:
        raise ValueError("expected N >= 4")
    if N%2 == 0:
        return (2,N//2),0,0
    b = N.bit_length()
    w = (b+1)//2
    if 1<<w > table_limit:
        raise MemoryError(f"this dense multiplier requires a table with at least 2^{w} entries")
    circuit = multiplier(w,b-1)
    if 1<<circuit.width > table_limit:
        raise MemoryError(f"largest table has 2^{circuit.width} entries")
    if method == "witness":
        return circuit.witness(N)
    if method == "packed":
        base = (1 << (w+1)) + int(odd_base)
        ring = Ring(base*base)
        f,_,ops = circuit.execute(N,ring,lambda j: 1+base*(1<<j))
        # The odd least bit is built into the network. Mark its contribution once.
        f = (f*(1+base)) % (base*base)
        s,c = divmod(f,base)
        return decode(N,c,s),ops+1,1
    if method == "gradient":
        c, bits, ops = circuit.execute(N,Ring(3),lambda j:1,reverse=True)
        s = c+sum((1<<j)*digit for j,digit in bits.items())
        return decode(N,c,s),ops,1
    if method == "prefix":
        pins = {}
        ops = 0
        for i in range(w-1,0,-1):
            pins[i] = 0
            c,_,work = circuit.execute(N,Ring(3),lambda j:1,pinned=pins)
            ops += work
            if not c:
                pins[i] = 1
        p = 1+sum(bit<<i for i,bit in pins.items())
        return decode(N,1,p),ops,w-1
    raise ValueError(method)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N",type=int)
    parser.add_argument("--method",choices=("packed","gradient","prefix","witness"),default="packed")
    parser.add_argument("--odd-base",action="store_true")
    args=parser.parse_args()
    factors,ops,passes=solve(args.N,args.method,odd_base=args.odd_base)
    print(f"factors = {factors}, scalar ring operations = {ops}, forward passes = {passes}")
