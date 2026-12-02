"""Exact twelve-component search in the exponent class 18 modulo 36. Requires SymPy."""
from functools import lru_cache
from math import gcd,prod
from sympy import factorint,isprime
from collections import Counter
import sys,time
@lru_cache(80000)
def factors(x):
    f=factorint(x)
    assert all(int(p)<2**64 and isprime(p) for p in f)
    assert prod(int(p)**int(e) for p,e in f.items())==x
    return tuple((int(p),int(e)) for p,e in f.items())
@lru_cache(100000)
def base(x):
    f=factors(x)
    return f[0][0] if len(f)==1 else 0
def vp(x,p):
    v=0
    while x%p==0:
        x//=p;v+=1
    return v
from math import gcd
from time import perf_counter
import sys
def search(k,minimum):
    found=[]; states=0
    def rec(a,b,lo,used,comp,r,spent):
        nonlocal states
        states+=1
        if a<=b:return
        # The even component has not yet been taken.
        floor=max(minimum,spent+r-1,(b//(a-b)).bit_length())
        # Enumerate the residue class a = 18 mod 36.
        floor += (18-floor)%36
        E=2**floor
        if r==1:
            # (Kx-b)(KE-b)=ab. Since Kx-b is a positive integer, bound E.
            K=a-b
            while K*E<=a*b+b:
                den=K*E-b
                num=b*(E+1)
                if num%den==0:
                    x=num//den
                    if x>=lo and x%2 and (p:=base(x)) and p not in used and {3,5,13,37,109}<=used|{p}:
                        found.append((E,*comp,x))
                E*=2**36
            return
        f=dict(factors(b))
        f.pop(2,None)
        if f.keys() & used:return
        for p in (3,5,13,37,109):
            if p not in used:
                f[p]=max(1,f.get(p,0))
        if len(f)>r:return
        # Every used odd prime has a finite remaining numerator budget.
        forbidden=[p**(vp(a,p)+1) for p in used]
        def allowed(z):return all((z+1)%d for d in forbidden)
        lo=max(lo,b//(a-b)+1)
        hi=r*b*(E+1)//(a*E-b*(E+1))
        def forced(p,e,lb):
            z=p**e
            while z<lb:z*=p
            return z
        Z=2**((floor+1-spent+r-1)//r)-1
        def possible(lb):
            mins=[forced(p,e,lb) for p,e in f.items()]
            z=lb|1
            for i in range(r-len(f)):
                while z<lb+250 and (not allowed(z) or (z<100000 and (not base(z) or base(z) in used or base(z) in f))):
                    z+=2
                mins.append(z);z+=2
            # At least one component supplies the average remaining 2-adic valuation.
            top=max(range(r),key=mins.__getitem__);mins[top]=max(Z,mins[top])
            u,v=b*(E+1),a*E
            for z in mins:u*=z+1;v*=z
            return u>=v
        if lo>hi or not possible(lo):return
        L,H=lo,hi
        while L<=H:
            m=(L+H)//2
            if possible(m):L=m+1
            else:H=m-1
        hi=H
        if len(f)==r:
            choices=[]
            for p,e in f.items():
                z=forced(p,e,lo)
                while z<=hi:
                    choices.append((z,p));z*=p
        else:
            choices=((z,base(z)) for z in range(lo|1,hi+1,2) if allowed(z))
        for x,p in choices:
            if not p or p in used or not allowed(x) or (p in f and x<p**f[p]):continue
            A,B=a*x,b*(x+1); g=gcd(A,B)
            rec(A//g,B//g,x+1,used|{p},comp+(x,),r-1,spent+vp(x+1,2))
    rec(2,1,3,set(),(),k-1,0)
    return states,found

if __name__ == '__main__':
    from three_free import verify
    verify()
    states, solutions = search(12, 18)
    expected = (262144, 3, 7, 11, 13, 19, 37, 79, 109, 157, 313, 625)
    assert solutions == [expected]
    assert prod(x+1 for x in expected) == 2*prod(expected)
    print('Visited states:', states)
    print('Unique product:', prod(expected))
