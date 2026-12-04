"""Match the rough-family width on ordinary controls and compute the exact accepted-draw rate."""
import json
from fractions import Fraction
from math import gcd
from pathlib import Path
from random import Random
from collision_sieve import compact
from orbit_analysis import bounded_divisor_totients, encoded, primes_through
from projected_sieve import recover
ROOT=Path(__file__).resolve().parent


def rate(p,q,width,primes):
    n=p*q
    g=gcd(p-1,q-1)
    u,v=(p-1)//g,(q-1)//g
    A=sum(bounded_divisor_totients(u,width*width,primes).values())
    B=sum(bounded_divisor_totients(v,width*width,primes).values())
    accepted=n-1-g*g
    return Fraction(p+q-2+g*g*(A*v+B*u-A*B-1),accepted)


def small():
    ps=primes_through(49)
    cases=0
    for p in (3,5,7):
        for q in (11,13,17,19):
            n=p*q
            for w in (1,2,3,4,7):
                hit=accepted=0
                for a in range(1,n):
                    if gcd(a,n)>1:
                        hit+=1
                    else:
                        b=pow(a,n-1,n)
                        if b==1:continue
                        hit+=any(1<gcd(pow(b,j,n)-1,n)<n for j in range(1,w*w+1))
                    accepted+=1
                assert Fraction(hit,accepted)==rate(p,q,w,ps)
                cases+=1
    return cases


if __name__=='__main__':
    width=128
    ps=primes_through(width*width)
    records=[]
    for r in json.loads((ROOT/'orbit_controls.json').read_text()):
        p,q=sorted(int(x,16) for x in r['labels'])
        n=int(r['N'],16)
        assert n==p*q
        sol=recover(n,width,Random(108731))
        if sol['status']=='factored': assert sol['factors']==[p,q]
        prob=rate(p,q,width,ps)
        records.append(dict(bits=n.bit_length(),rep=r['rep'],exact_accepted_draw_probability=encoded(prob),
                            result=compact(sol)))
        print(n.bit_length(),sol['status'],round(sol['seconds'],4),encoded(prob)['floor_log2'],flush=True)
    (ROOT/'matched_projection.json').write_text(json.dumps(dict(width=width,seed=108731,small_checks=small(),rows=records),indent=2)+'\n')
