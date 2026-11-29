"""Exhaustively compare normalized multiplier parities at every reached cut for small products."""
from itertools import combinations
from math import gcd, isqrt
import json

from parity import HERE, domain, signed_sum

def run():
    primes=[p for p in range(3,256,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
    tests=0
    products=0
    for q,p in combinations(primes,2):
        if q.bit_length()!=p.bit_length():
            continue
        products+=1
        n=p*q
        a,b=domain(n)
        while a<b:
            m=(a+b)//2
            inside=(a<=p<=m)
            for mult in (1,2,3,5,6,9,15,17,35):
                if gcd(n,mult)!=1:
                    continue
                allowed=sum(gcd(j,2*mult)==1 for j in range(a,m+1))
                assert (allowed-signed_sum(n*mult,a,m))%2==int(inside)
                tests+=1
            if inside:
                b=m
            else:
                a=m+1
    data=dict(products=products,coprime_multiplier_cut_checks=tests,
              multipliers=[1,2,3,5,6,9,15,17,35])
    (HERE/"multiplier-tests.json").write_text(json.dumps(data,indent=2)+"\n")
    print(data)
if __name__=="__main__":
    run()
