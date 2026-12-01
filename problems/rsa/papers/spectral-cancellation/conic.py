#!/usr/bin/env python3
"""Independent tests of quadratic character/conic cancellation; public challenge only."""
from math import gcd,isqrt
from itertools import combinations
import json,time
from pathlib import Path
from sympy import primerange
ROOT=Path(__file__).resolve().parent
N280=int('1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789')
def jacobi(a,n):
    a%=n;s=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):s=-s
        a,n=n,a
        if a%4==n%4==3:s=-s
        a%=n
    return s if n==1 else 0

def conic_count(n,a):
    h=[0]*n
    for x in range(n):h[x*x%n]+=1
    return sum(h[(1+a*y*y)%n] for y in range(n))

def r_from_gap(n,k):
    d=k-(n-1);s=isqrt(d*d+4*n)
    assert s*s==d*d+4*n and s%2==d%2
    p,q=(s+d)//2,(s-d)//2
    assert 1<p<n and 1<q<n and p*q==n
    return n+1-s

def prime_power_count(n,l,k):
    sign=jacobi(n,l);assert sign
    if sign==-1:return (l-1)*l**(k-1)//2
    return 2+(l-3)*l**(k-1)//2+(l-1)*sum(l**(k-2*j-1) for j in range(1,(k-1)//2+1))

def verify():
    t=time.perf_counter();counts={'conic':0,'character':0,'negative_jacobi_decode':0,'zero_decode':0,'sum_residue_prime_power':0,'generalized_dedekind':0}
    ps=list(primerange(3,48))
    for p,q in combinations(ps,2):
        n=p*q;phi=(p-1)*(q-1)
        aa=range(1,n) if n<160 else [1,2,3,4,5,7,11,13,17,19,n-1,n-2,p,q]
        for a in aa:
            if gcd(a,n)!=1:continue
            ep,eq=jacobi(a,p),jacobi(a,q);j=ep*eq
            k=conic_count(n,a);assert k==(p-ep)*(q-eq);counts['conic']+=1
            vals=[jacobi(x*x-a,n) for x in range(n)]
            assert sum(vals)==1;assert sum(v==0 for v in vals)==n-(p-1-ep)*(q-1-eq);counts['character']+=1
            if j==-1:
                assert r_from_gap(n,k)==phi;counts['negative_jacobi_decode']+=1
                z=vals.count(0);assert z%2==0 and 1<z//2<n and n%(z//2)==0
                assert n+1-z//2-n//(z//2)==phi;counts['zero_decode']+=1
    for l in (3,5,7,11,13,17,19):
        for k in range(1,6):
            m=l**k
            if m>30000:break
            for n in range(1,min(m,51)):
                if gcd(n,m)!=1:continue
                sums={(x+n*pow(x,-1,m))%m for x in range(1,m) if gcd(x,m)==1}
                assert len(sums)==prime_power_count(n,l,k),(n,l,k,len(sums),prime_power_count(n,l,k))
                counts['sum_residue_prime_power']+=1
    def dnum(a,b):
        return sum((2*x-b)*(2*(a*x%b)-b) for x in range(1,b) if a*x%b)
    for a in range(1,66):
        for b in range(1,66):
            assert 3*(a*a*dnum(a,b)+b*b*dnum(b,a))==a*b*(a*a+b*b+gcd(a,b)**2-3*a*b),(a,b)
            counts['generalized_dedekind']+=1
    counts['elapsed_wall_s']=time.perf_counter()-t
    print(json.dumps(counts,indent=2));(ROOT/'checks.json').write_text(json.dumps(counts,indent=2)+'\n')
if __name__=='__main__':verify()
