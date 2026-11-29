"""Fixed layouts with verifiable, worst-case finite-size coverage bounds."""
from dataclasses import asdict
from functools import lru_cache
from math import gcd, isqrt, prod
import argparse
import json
from sum_search import Plan, Wing, balanced_domain, ceil_div, half_sums, search

# (left moduli, right moduli, copies on left and right).
LAYOUTS={
    65536: ((9,25,7,11,13),(8,17,19,23,31),6,1),
    1048576: ((8,9,25,7,11,13,19),(17,23,29,31,41),5,1),
}


def total_width_bound(b):
    """Ceiling of 2^b*(3/4-1/sqrt(2)), without real arithmetic."""
    if b<2:
        raise ValueError("factor bit length must be at least two")
    return 3*(1<<(b-2))-isqrt(1<<(2*b-1))


@lru_cache(maxsize=None)
def largest_local_count(m):
    """Exhaust all N unit classes. Check using a second, discriminant criterion."""
    sq={d*d%(2*m) for d in range(2*m)}
    most=0
    for r in range(1,2*m,2):
        if gcd(r,m)==1:
            direct={h for h in range(m) if (h*h-r)%(2*m) in sq}
            assert direct==set(half_sums(r,m))
            most=max(most,len(direct))
    return most


def make_plan(budget,count):
    left,right,k,l=LAYOUTS[budget]
    def wing(moduli):
        return Wing(moduli,prod(moduli),prod(count(m) for m in moduli))
    return Plan(wing(left),wing(right),k,l)


def guarantee(budget):
    plan=make_plan(budget,largest_local_count)
    assert plan.cost<=budget
    b=2
    while total_width_bound(b+1)<=plan.width:
        b+=1
    d=b
    while ceil_div(total_width_bound(d+1),4)<=plan.width:
        d+=1
    return {'nominal_budget':budget,'worst_case_list_entries':plan.cost,
            'H_positions':plan.width,'guaranteed_product_bits':2*b,
            'guaranteed_direction_bits':2*d,'worst_case_plan':asdict(plan)}


def solve(n,bits,budget):
    start,end,split=balanced_domain(n,bits)
    left,right,_,_=LAYOUTS[budget]
    for m in left+right:
        g=gcd(n,m)
        if 1<g<n:
            p=min(g,n//g)
            return (p**4 << (2*bits))>n**3,p,0
    plan=make_plan(budget,lambda m:len(half_sums(n,m)))
    result=search(n,start,end-start,plan)
    work=result.baby_entries+result.giant_lookups
    if result.p is not None:
        return (result.p**4 << (2*bits))>n**3,result.p,work
    if result.stop>=end:
        raise ValueError("full sum range contains no promised factor pair")
    # G is the exact continuous geometric midpoint. H-Hmin for p>G is
    # at most a quarter of the width on the log band, including rounding.
    if result.stop>=split or plan.width>=ceil_div(total_width_bound(bits),4):
        return False,None,work
    return None,None,work


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--N',type=int)
    ap.add_argument('--budget',type=int,choices=sorted(LAYOUTS),default=1048576)
    args=ap.parse_args()
    if args.N:
        sign,p,entries=solve(args.N,args.N.bit_length()//2,args.budget)
        print(json.dumps({'above':sign,'p':p,'q':args.N//p if p else None,
                          'list_entries':entries},indent=2))
    else:
        print(json.dumps([guarantee(b) for b in LAYOUTS],indent=2))
