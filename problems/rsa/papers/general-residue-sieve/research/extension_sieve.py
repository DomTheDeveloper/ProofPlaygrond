"""Search in a random monic polynomial algebra of any public positive degree."""
import argparse
import json
from math import gcd, isqrt
from random import Random, SystemRandom
from time import perf_counter

from collision_sieve import compact, solve
from orbit_sieve import coordinates


def multiply(a,b,f,n):
    d=len(f)
    c=[0]*(2*d-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    for i in range(len(c)-1,d-1,-1):
        lead=c[i]%n
        for j,x in enumerate(f):
            c[i-d+j]-=lead*x
    return tuple(x%n for x in c[:d])


def power(z,e,f,n):
    out=(1,)+(0,)*(len(f)-1)
    while e:
        if e&1: out=multiply(out,z,f,n)
        z=multiply(z,z,f,n)
        e//=2
    return out


def shot(n,d,w,rng,E):
    f=tuple(rng.randrange(n) for _ in range(d))
    z=tuple(rng.randrange(n) for _ in range(d))
    b=power(z,E,f,n)
    one=(1,)+(0,)*(d-1)
    if b==one: return None
    current=one
    points=[]
    for _ in range(w):
        points.append(current)
        current=multiply(current,b,f,n)
    stride=current
    for _ in range(w):
        points.append(current)
        current=multiply(current,stride,f,n)
    for c in range(d):
        crossing=solve(n,(pt[c] for pt in points))
        if crossing['status']=='factor':
            i,j=crossing['indices']
            value=(points[i][c]-points[j][c])%n
            divisor=gcd(n,value)
            assert divisor==crossing['factor']
            return dict(polynomial_low_coefficients=list(f),seed_element=list(z),projected=list(b),
                        width=w,coordinate=c,mark_indices=[i,j],residue=value,**coordinates(n,divisor))
    return None


def recover(n,d,max_width=None,rng=None):
    if n<15 or n%2==0 or isqrt(n)**2==n or d<1 or (max_width is not None and max_width<1):
        raise ValueError("expected an odd distinct semiprime, positive degree and positive width")
    rng=SystemRandom() if rng is None else rng
    width,trials=1,0
    exponent=n**d-1
    start=perf_counter()
    while True:
        for _ in range(32*d*d):
            trials+=1
            out=shot(n,d,width,rng,exponent)
            if out is not None:
                return dict(status='factored',bits=n.bit_length(),degree=d,trials=trials,
                            seconds=perf_counter()-start,**out)
        if max_width is not None and width==max_width:
            return dict(status='bounded_miss',bits=n.bit_length(),degree=d,trials=trials,
                        width=width,seconds=perf_counter()-start)
        width=2*width if max_width is None else min(2*width,max_width)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('N',type=lambda s:int(s,0))
    ap.add_argument('--degree',type=int,required=True)
    ap.add_argument('--max-width',type=int,required=True,help='0 requests the complete randomized construction')
    ap.add_argument('--seed',type=int)
    a=ap.parse_args()
    print(json.dumps(compact(recover(a.N,a.degree,a.max_width or None,None if a.seed is None else Random(a.seed))),indent=2))
