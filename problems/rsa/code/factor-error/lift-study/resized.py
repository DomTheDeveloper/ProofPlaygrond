"""Calibrate copy counts to each input, within the existing table budget."""
from functools import lru_cache
from math import prod
from experiment import portfolio
from sum_search import Plan, Wing, _copies_for_budget, _copies_for_width


@lru_cache(maxsize=None)
def shapes(budget):
    compact,all_designs=portfolio(budget)
    return sorted({(layout.left,layout.right) for layout in compact+all_designs})


def select_resized(n,wanted,budget,previous):
    from sum_search import half_sums
    counts={}
    def count(m):
        if m not in counts:
            counts[m]=len(half_sums(n,m))
        return counts[m]
    # Equal density at a higher 2-power adds no new sieve information.
    powers=[]
    for m in (8,16,32,64,128,256):
        c=count(m)
        if not powers or m*count(powers[-1])>powers[-1]*c: powers.append(m)
    best=previous
    score=(min(best.width,wanted),-best.cost)
    for left,right in shapes(budget):
        a0,b0=prod(map(count,left)),prod(map(count,right))
        M0=prod(left)*prod(right)
        for m in powers:
            a=a0*count(m)//count(8) if 8 in left else a0
            b=b0*count(m)//count(8) if 8 in right else b0
            if a+b>budget: continue
            period=M0*m//8
            bound=period*(budget**2//(4*a*b)-1)
            if min(bound,wanted)<score[0]: continue
            required=(wanted+period-1)//period+1
            pairs=_copies_for_budget(a,b,budget)
            if bound>=wanted: pairs.update(_copies_for_width(required,a,b,budget))
            for k,l in pairs:
                s=(min((k*l-1)*period,wanted),-a*k-b*l)
                if s>score:
                    ml=tuple(m if x==8 else x for x in left)
                    mr=tuple(m if x==8 else x for x in right)
                    best=Plan(Wing(ml,prod(ml),a),Wing(mr,prod(mr),b),k,l)
                    score=s
    return best
