"""Prove which unit is fundamental by combining compact relations and excluding prime indices."""
from dataclasses import dataclass
from fractions import Fraction
from sympy import primerange
from giant_regulator import giant_regulator
from midpoint import locate
from relations import SearchStats, factor_base, rows, dependences, verify_unit
from unit_relation import interval_for_relation


def gcd_distances(u,v,bound):
    """Given U=mR,V=nR and R>=bound, rigorously enclose gcd(m,n)R."""
    ulo,uhi=u
    vlo,vhi=v
    if min(ulo,vlo,bound)<=0:
        raise ValueError('positive unit intervals and regulator floor required')
    proposal=((ulo+uhi)/(vlo+vhi)).limit_denominator(int(vhi//bound))
    p,q=proposal.numerator,proposal.denominator
    if p<=0:
        return None
    err=max(abs(q*ulo-p*vhi),abs(q*uhi-p*vlo))
    if err>=bound:
        return None
    lo,hi=max(ulo/p,vlo/q),min(uhi/p,vhi/q)
    if lo>hi:
        raise ArithmeticError('unit ratios disagree')
    return lo,hi


def divide_if_unit(n, g, ell, floor):
    lo,hi=g[0]/ell,g[1]/ell
    infra,left,_,steps,_=locate(n,lo,hi)
    state=left
    for k in range(steps+1):
        if (state.p,state.q)==(infra.root,1):
            a,b=Fraction(state.lo,infra.scale),Fraction(state.hi,infra.scale)
            low,high=max(lo,a),min(hi,b)
            if low<=high:
                if max(abs(g[0]-ell*b),abs(g[1]-ell*a))>=floor:
                    raise ArithmeticError('inadequate interval for unit division')
                return low,high
        if k<steps:
            state=infra.forward(state)
    return None


@dataclass(frozen=True)
class IndexResult:
    regulator: tuple | None
    floor: int
    relations: int
    unit_digits: tuple
    prime_tests: int
    divided_by: tuple
    reason: str | None = None


def unit_index_regulator(n, *, bound=18000, span=4_000_000, babies=300_000, giants=100_000,
                         digits=85, max_relations=12, max_prime_index=15000):
    if min(bound,span,max_prime_index,max_relations) < 1 or bound < 3:
        raise ValueError('positive search budgets and a factor bound >= 3 are required')
    proof=giant_regulator(n,babies,giants,digits)
    if proof.regulator is not None:
        return IndexResult(proof.regulator,proof.lower_bound,0,(),0,())
    floor=proof.lower_bound
    if floor<1:
        raise ValueError('more giant coverage is needed')
    stats=SearchStats()
    base=factor_base(n,bound)
    stream=dependences(rows(n,bound,span,base,stats,True,32768),stats)
    g=None
    sizes=[]
    for coefficients in stream:
        verify_unit(n,coefficients,bound)
        coarse=interval_for_relation(n,coefficients)
        if coarse.lower<=1:
            continue
        size=coarse.upper.adjusted()+1
        sizes.append(size)
        # The smallest nonzero distance between reduced rationals of denominator H
        # is >=1/H^2. Keep additional digits for the two cross-products.
        fine=interval_for_relation(n,coefficients,extra_digits=max(digits+20,2*size+30))
        u=tuple(map(Fraction,(fine.lower,fine.upper)))
        if g is None:
            g=u
        else:
            smaller=gcd_distances(g,u,floor)
            if smaller is not None:
                g=smaller
        if g[1]//floor<=max_prime_index or len(sizes)>=max_relations:
            break
    if g is None or g[1]//floor>max_prime_index:
        return IndexResult(None,floor,len(sizes),tuple(sizes),0,(),
                           'The relation budget left the unit index undetermined.')
    tests=0
    divisions=[]
    for ell in primerange(2,int(g[1]//floor)+1):
        while ell<=g[1]//floor:
            tests+=1
            smaller=divide_if_unit(n,g,ell,floor)
            if smaller is None:
                break
            g=smaller
            divisions.append(ell)
        if ell>g[1]//floor:
            break
    if g[1]-g[0]>=Fraction(1,10**digits):
        raise ArithmeticError('final regulator interval is too wide')
    return IndexResult(g,floor,len(sizes),tuple(sizes),tests,tuple(divisions))
