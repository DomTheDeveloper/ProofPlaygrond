"""Certified finite solver for equal-bit primes or primes one bit apart."""
import argparse
import json
from dataclasses import dataclass
from functools import lru_cache
from math import isqrt
from experiment import HERE,PRIMES,plan_window,select,search,total_width_bound
from resized import select_resized


@lru_cache(maxsize=2)
def advertised_width(budget):
    return next(r['minimum_width'] for r in json.loads((HERE/'portfolios.json').read_text())
                if r['budget']==budget)


@dataclass(frozen=True)
class Domain:
    start: int
    stop: int
    split: int
    numerator: int
    denominator: int
    width_bound: int

    def above(self,n,p):
        return p**4*self.denominator**2 > n*self.numerator**2


def domain(n,gap=0):
    if n<=3 or n%2==0 or gap not in (0,1):
        raise ValueError('expected a product of distinct odd primes and max bit gap 0 or 1')
    length=n.bit_length()
    b=(length+1)//2
    B=1<<b
    even=length%2==0
    use_ratio=even if gap==0 else not even
    num,den=(n,B) if use_ratio else (B//2,1)
    max_q = 2*B-1 if gap == 1 and even else B-1
    lo=max((num+den-1)//den,(n+max_q-1)//max_q)
    start=isqrt(n-1)+1
    if lo>isqrt(n): raise ValueError('promised factor band is empty')
    stop=(lo*lo+n)//(2*lo)+1
    mid=isqrt(isqrt(n*num*num//(den*den)))
    split=max(start,min(stop,(mid*mid+n+2*mid-1)//(2*mid)))
    divisor=4 if even else 8
    width=total_width_bound(b) if gap==0 else (B+divisor-1)//divisor
    return Domain(start,stop,split,num,den,width)


def solve(n,budget=1048576,gap=0):
    d=domain(n,gap)
    for p in PRIMES:
        if n%p==0:
            factor=min(p,n//p)
            return factor,d.above(n,factor),0
    width=d.stop-d.start
    old=plan_window(n,width,budget)
    plan=select_resized(n,width,budget,old)
    if plan.width < min(width,advertised_width(budget)):
        plan=select(n,width,budget,plan)
    outcome=search(n,d.start,width,plan)
    used=outcome.baby_entries+outcome.giant_lookups
    assert used<=budget
    if outcome.p is not None:
        return outcome.p,d.above(n,outcome.p),used
    if outcome.stop>=d.stop:
        raise ValueError('complete interval did not contain a promised pair')
    if outcome.stop>=d.split or plan.width>=(d.width_bound+3)//4:
        return None,False,used
    return None,None,used


if __name__=='__main__':
    cmd=argparse.ArgumentParser(description=__doc__)
    cmd.add_argument('N',type=int)
    cmd.add_argument('--budget',choices=(65536,1048576),type=int,default=1048576)
    cmd.add_argument('--max-bit-gap',choices=(0,1),type=int,default=0)
    args=cmd.parse_args()
    p,above,used=solve(args.N,args.budget,args.max_bit_gap)
    print(json.dumps({'p':p,'q':args.N//p if p else None,'above_midpoint':above,
                      'entries_used':used},indent=2))
