"""Exact finite-field example and comparison of dimension parameters on a finite census."""
import json
from math import gcd, isqrt
from pathlib import Path


def quadratic_power(x,y,e,delta,n):
    def mul(a,b):
        return ((a[0]*b[0]+delta*a[1]*b[1])%n,(a[0]*b[1]+a[1]*b[0])%n)
    result=(1,0)
    a=(x%n,y%n)
    while e:
        if e&1: result=mul(result,a)
        a=mul(a,a)
        e//=2
    return result


def census(limit):
    ps=[p for p in range(3,limit,2) if all(p%i for i in range(2,isqrt(p)+1))]
    best={}
    pairs=0
    for i,p in enumerate(ps):
        for q in ps[i+1:]:
            if q>2*p: break
            pairs+=1
            signed=min((p-s)//gcd(p-s,q-t) for s in (-1,1) for t in (-1,1))
            for d in range(2,7):
                u=(p**d-1)//gcd(p**d-1,q**d-1)
                if d not in best or signed*best[d]['U']>best[d]['signed']*u:
                    best[d]=dict(p=p,q=q,signed=signed,U=u)
    return dict(primes_below=limit,balanced_pairs=pairs,maximum_ratios=best)


if __name__=='__main__':
    n=2911
    # Public quadratic T²−delta and seed, checked after obtaining a proper gcd.
    delta, base = 7, (2,1)
    b = quadratic_power(*base,n*n-1,delta,n)
    ds = [gcd(n,b[0]-1), gcd(n,b[1])]
    case = dict(N=n,delta=delta,base=base,projected=b,coordinate_gcds=ds,
                public_exponent=n*n-1,width=1)
    assert ds==[41,41] and n//ds[0]==71
    assert pow(delta,20,41)==40 and pow(delta,35,71)==70
    (Path(__file__).with_name('dimension_demo.json')).write_text(json.dumps(dict(example=case,census=census(1000)),indent=2)+'\n')
    print(case)
