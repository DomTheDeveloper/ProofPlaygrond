"""A bounded, CRT-sieved meet-in-the-middle search for the half-sum of two primes.

The inputs are ordinary integers. One covered position denotes one possible
integer H=(p+q)/2. A collision is accepted only after exact multiplication.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from math import gcd, isqrt, log, prod


def ceil_div(n: int, d: int) -> int:
    return -(-n//d)


def ceil_sqrt(n: int) -> int:
    return isqrt(n-1)+1 if n else 0


def balanced_domain(n: int, bits: int) -> tuple[int, int, int]:
    """Return H_min, exclusive H_max, and the exclusive end of the p>midpoint half."""
    if bits < 2 or n % 2 == 0 or n.bit_length() != 2*bits:
        raise ValueError("expected an odd full-width product of two equal-bit primes")
    l = max(1 << (bits-1), ceil_div(n, (1 << bits)-1))
    u = isqrt(n)
    if l > u:
        raise ValueError("empty smaller-factor interval")
    m = isqrt(isqrt(n**3 >> (2*bits)))
    start = ceil_sqrt(n)
    stop = (l*l+n)//(2*l)+1
    split = max(start,min(stop,ceil_div(m*m+n, 2*m)))
    return start,stop,split


@lru_cache(maxsize=8192)
def _local_half_sums(nmod: int, m: int) -> tuple[int, ...]:
    """Odd representatives mod 2m also handle division by 2 at the 2-power."""
    ring=2*m
    return tuple(sorted({((u+nmod*pow(u,-1,ring))//2) % m
                         for u in range(1,ring,2) if gcd(u,m)==1}))


def half_sums(n: int, m: int) -> tuple[int, ...]:
    if gcd(n,m)!=1 or n%2==0:
        raise ValueError("odd N must be a unit modulo the sieve modulus")
    return _local_half_sums(n%(2*m),m)


@dataclass(frozen=True)
class Wing:
    moduli: tuple[int,...]
    period: int
    classes: int


@dataclass(frozen=True)
class Plan:
    left: Wing
    right: Wing
    left_copies: int
    right_copies: int

    @property
    def period(self) -> int:
        return self.left.period*self.right.period

    @property
    def width(self) -> int:
        # One period accounts for the carry in adding two CRT representatives.
        return (self.left_copies*self.right_copies-1)*self.period

    @property
    def cost(self) -> int:
        return self.left_copies*self.left.classes + self.right_copies*self.right.classes


def _layout(items):
    parts=[[],[]]
    size=[1,1]
    periods=[1,1]
    for m,c in sorted(items,key=lambda item:(item[1],item[0]),reverse=True):
        side=int((size[1],periods[1]) < (size[0],periods[0]))
        parts[side].append(m)
        size[side]*=c
        periods[side]*=m
    return tuple(Wing(tuple(sorted(parts[i])),periods[i],size[i]) for i in range(2))


def _copies_for_width(required, a, b, budget):
    # For fixed KL, the continuous minimum of aK+bL occurs at K=sqrt(bKL/a).
    # Check nearby integers in both orientations, plus the endpoints.
    pairs=set()
    for x,y,swap in ((a,b,False),(b,a,True)):
        mid=isqrt(required*y//x)
        for k in {1,required,*range(max(1,mid-2),min(required,mid+2)+1)}:
            l=ceil_div(required,k)
            pairs.add((l,k) if swap else (k,l))
    return [(k,l) for k,l in pairs if a*k+b*l<=budget]


def _copies_for_budget(a,b,budget):
    pairs=set()
    for x,y,swap in ((a,b,False),(b,a,True)):
        mid=budget//(2*x)
        cap=(budget-y)//x
        for k in {1,cap,*range(max(1,mid-3),min(cap,mid+3)+1)}:
            if k>=1:
                l=(budget-k*x)//y
                if l>=1:
                    pairs.add((l,k) if swap else (k,l))
    return pairs


def plan_window(n: int, wanted: int, budget: int, *, sieve: bool=True) -> Plan:
    """Choose a computed layout, using only N, width and a list-entry budget.

    If eligible layouts cover the requested interval, prefer the cheapest one.
    Otherwise prefer the longest certified window. This is a heuristic choice
    of layout; the coverage of the selected layout is an exact guarantee.
    """
    if n < 3 or n%2==0 or budget<3 or wanted<1:
        raise ValueError("expected odd N >= 3, positive width, budget >= 3")
    options=[()]
    if sieve:
        primes=(5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61)
        common=[(m,len(half_sums(n,m))) for m in primes if n%m]
        twos=[(m,len(half_sums(n,m))) for m in (8,16,32,64,128,256)]
        threes=([(m,len(half_sums(n,m))) for m in (3,9,27)] if n%3 else [])
        # Keep small powers whose admissible fractions actually improve.
        def improvements(powers):
            out=[]
            for m,c in powers:
                if not out or m*out[-1][1]>out[-1][0]*c:
                    out.append((m,c))
            return out
        for two in improvements(twos):
            for three in improvements(threes) or [None]:
                items=common+[two]+([three] if three else [])
                def efficiency(item):
                    m,c=item
                    return float('inf') if c==1 else log(m/c)/log(c)
                chosen=[]
                count=1
                for m,c in sorted(items,key=efficiency,reverse=True):
                    if count*c > (budget*budget)//4:
                        break
                    count*=c
                    chosen.append((m,c))
                    options.append(tuple(sorted(chosen)))
    best=None
    best_key=None
    for items in sorted(set(options)):
        left,right=_layout(items)
        a,b=left.classes,right.classes
        if a+b>budget:
            continue
        period=left.period*right.period
        required=ceil_div(wanted,period)+1
        pairs=_copies_for_budget(a,b,budget)
        if required <= (budget*budget)//(4*a*b):
            pairs.update(_copies_for_width(required,a,b,budget))
        for k,l in sorted(pairs):
            plan=Plan(left,right,k,l)
            if plan.width<=0:
                continue
            key=(min(plan.width,wanted),-plan.cost,-plan.left.classes*plan.left_copies)
            if best_key is None or key>best_key:
                best,best_key=plan,key
    if best is None:
        raise ArithmeticError("no positive-width layout")
    return best


def _crt_offsets(n: int, start: int, wing: Wing, other_period: int) -> list[int]:
    """All i for which start+other_period*i is locally an admissible H."""
    residues=[0]
    period=1
    for m in wing.moduli:
        scale=pow(other_period,-1,m)
        local=[(v-start)*scale % m for v in half_sums(n,m)]
        inv=pow(period,-1,m)
        residues=[r+period*((v-r)*inv % m) for r in residues for v in local]
        period*=m
    return sorted(residues)


def _powers(unit: int, offsets: list[int], n: int):
    """Evaluate powers at sorted exponents, caching only step sizes."""
    powers={}
    last=0
    value=1
    for j in offsets:
        delta=j-last
        mult=powers.get(delta)
        if mult is None:
            mult=pow(unit,delta,n)
            powers[delta]=mult
        value=value*mult % n
        yield j,value
        last=j


@dataclass
class Result:
    start: int
    stop: int
    p: int | None
    q: int | None
    baby_entries: int
    giant_lookups: int
    fingerprint_candidates: int


def search(n: int, start: int, wanted: int, plan: Plan, *, base: int=2,
           fingerprint_bits: int=80) -> Result:
    """Search the small-product benchmark. On a miss, exclude [start,stop).

    Exclusion assumes that N is the product of two distinct odd primes. Both
    the modular identity and the coverage of the two CRT wings use that promise.
    Repeated group values and truncated fingerprints retain *every* exponent.
    """
    if n.bit_length() > 160:
        raise ValueError("use exclude() for full-size arithmetic certificates")
    if n<3 or n%2==0 or gcd(n,base)!=1 or wanted<1 or fingerprint_bits<0:
        raise ValueError("invalid modulus, non-unit base, width, or fingerprint size")
    stop=start+min(wanted,plan.width)
    if start<ceil_sqrt(n):
        raise ValueError("a half-sum search starts at or above ceil(sqrt(N))")
    if gcd(plan.left.period,plan.right.period)!=1:
        raise ValueError("CRT wing periods must be coprime")
    def checked(wing):
        if prod(wing.moduli)!=wing.period or prod(len(half_sums(n,m)) for m in wing.moduli)!=wing.classes:
            raise ValueError("plan does not match the input")
    checked(plan.left)
    checked(plan.right)
    if plan.left_copies<1 or plan.right_copies<1 or plan.width<=0:
        raise ValueError("the plan must cover a positive interval")
    left,right=plan.left.period,plan.right.period
    period=plan.period
    mask=(1<<fingerprint_bits)-1
    baby={}
    lift=pow(base,period,n)
    offsets=_crt_offsets(n,start,plan.left,right)
    for i,value in _powers(pow(base,right,n),offsets,n):
        exponent=i*right
        for k in range(plan.left_copies):
            key=value & mask
            old=baby.get(key)
            if old is None:
                baby[key]=exponent
            elif isinstance(old,int):
                baby[key]=[old,exponent]
            else:
                old.append(exponent)
            if k+1<plan.left_copies:
                exponent+=period
                value=value*lift % n
    entries=len(offsets)*plan.left_copies
    lookups=candidates=0
    # z = V*i + k*M + U*j + (ell*K-1)*M. Subtract its right part
    # from the known group element base^((N+1)/2-start).
    target=pow(base,(n+1)//2-start+period,n)
    step=pow(lift,-plan.left_copies,n)
    offsets=_crt_offsets(n,start,plan.right,left)
    for j,value in _powers(pow(base,-left,n),offsets,n):
        lookup=target*value % n
        right_part=j*left-period
        for ell in range(plan.right_copies):
            lookups+=1
            hits=baby.get(lookup & mask)
            if hits is not None:
                for left_part in (hits,) if isinstance(hits,int) else hits:
                    candidates+=1
                    h=start+left_part+right_part
                    if start<=h<stop:
                        d=isqrt(h*h-n)
                        if d*d==h*h-n:
                            p,q=h-d,h+d
                            if 1<p<q and p*q==n:
                                return Result(start,stop,p,q,entries,lookups,candidates)
            if ell+1<plan.right_copies:
                right_part+=plan.left_copies*period
                lookup=lookup*step % n
    return Result(start,stop,None,None,entries,lookups,candidates)


@dataclass
class Exclusion:
    start: int
    stop: int
    disjoint: bool
    baby_entries: int
    giant_lookups: int


def exclude(n: int, start: int, wanted: int, plan: Plan, *, base=2, fingerprint_bits=80) -> Exclusion:
    """A one-sided emptiness certificate. Retain fingerprints only, with no exponents."""
    if n<3 or n%2==0 or gcd(n,base)!=1 or wanted<1 or fingerprint_bits<1 or start<ceil_sqrt(n):
        raise ValueError("invalid exclusion parameters")
    if plan.width<1 or min(plan.left_copies,plan.right_copies)<1:
        raise ValueError("the layout must cover a positive interval")
    all_moduli=plan.left.moduli+plan.right.moduli
    if any(gcd(m,q)!=1 for i,m in enumerate(all_moduli) for q in all_moduli[:i]):
        raise ValueError("the local moduli must be pairwise coprime")
    for wing in (plan.left,plan.right):
        if prod(wing.moduli)!=wing.period or prod(len(half_sums(n,m)) for m in wing.moduli)!=wing.classes:
            raise ValueError("layout does not match N")
    stop=start+min(wanted,plan.width)
    mask=(1<<fingerprint_bits)-1
    period=plan.period
    left,right=plan.left.period,plan.right.period
    lift=pow(base,period,n)
    baby=set()
    positions=_crt_offsets(n,start,plan.left,right)
    for _,value in _powers(pow(base,right,n),positions,n):
        for k in range(plan.left_copies):
            baby.add(value & mask)
            if k+1<plan.left_copies:
                value=value*lift % n
    entries=len(positions)*plan.left_copies
    target=pow(base,(n+1)//2-start+period,n)
    step=pow(lift,-plan.left_copies,n)
    lookups=0
    positions=_crt_offsets(n,start,plan.right,left)
    for _,value in _powers(pow(base,-left,n),positions,n):
        lookup=target*value % n
        for ell in range(plan.right_copies):
            lookups+=1
            if lookup & mask in baby:
                return Exclusion(start,stop,False,entries,lookups)
            if ell+1<plan.right_copies:
                lookup=lookup*step % n
    return Exclusion(start,stop,True,entries,lookups)


def midpoint_direction(n, bits, *, budget=65536, sieve=True):
    start,stop,split=balanced_domain(n,bits)
    plan=plan_window(n,stop-start,budget,sieve=sieve)
    result=search(n,start,stop-start,plan)
    if result.p is not None:
        sign=(result.p**4 << (2*bits))>n**3
    elif result.stop>=stop:
        raise ValueError("completed the full sum range without finding the promised pair")
    elif result.stop>=split:
        sign=False
    else:
        sign=None
    return sign,result,plan


if __name__=='__main__':
    import argparse,json
    from dataclasses import asdict
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('N',type=int)
    cli.add_argument('--budget',type=int,default=65536,help='maximum baby entries + giant lookups')
    args=cli.parse_args()
    bits=args.N.bit_length()//2
    if args.N.bit_length()<=160:
        sign,result,plan=midpoint_direction(args.N,bits,budget=args.budget)
    else:
        start,stop,split=balanced_domain(args.N,bits)
        plan=plan_window(args.N,stop-start,args.budget)
        result=exclude(args.N,start,stop-start,plan)
        sign=False if result.disjoint and result.stop>=split else None
    print(json.dumps({'above_midpoint':sign,'result':asdict(result),'layout':asdict(plan),
                      'guaranteed_layout_width':plan.width},indent=2))
