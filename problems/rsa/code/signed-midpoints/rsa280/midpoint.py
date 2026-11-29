from math import isqrt,log2,gcd
from decimal import Decimal as Z,getcontext
import numpy as np
from sympy import primerange,kronecker_symbol,mobius
n=int('1790707753365795418841729699379193276395981524363782327873718589639655966058'
'5783742549640396449103593468573113599487089842785784500698716853446786525536'
'5503525160280656363736307175332772875499505341538927978510751699922197178159'
'7724733184279534477239566789173532366357270583106789')
r=isqrt(n);u=2**464-1;t=(r+1+u)//2;g=r+isqrt(u-r);g2=r+isqrt((g-r+1)*(u-r))
assert n.bit_length()==928 and len(str(n))==280
def h(x):return (x*x+n)//(2*x)
print('first raw candidates',h(g)-r,'first candidate nonsquare?',isqrt((r+1)**2-n)**2 != (r+1)**2-n,'second log',log2(h(g2)-h(g)),flush=True)
K=1<<34
def scan(start):
    mod=1;rs=np.array([0],dtype=np.int64)
    for m in [64,27,5,7,11,13,17,19]:
        sq={x*x%m for x in range(m)}
        good=[i for i in range(m) if ((start+i)**2-n)%m in sq]
        inv=pow(mod,-1,m)
        rs=np.concatenate([rs+mod*(((a-rs%m)*inv)%m) for a in good])
        mod*=m
    cand=np.concatenate([k+rs[rs<K-k] for k in range(0,K,mod)])
    for p in primerange(23,720):
        ok=np.array([pow(((start+i)**2-n)%p,(p-1)//2,p) in (0,1) for i in range(p)])
        cand=cand[ok[cand%p]]
        if len(cand)==0: break
    print('last modulus',p,'survivors',len(cand),flush=True)
    assert len(cand)==0
a=h(t)-K//2+1
scan(a);scan(r+1)
def upper(h):return h+isqrt(h*h-n)
def lower(h):return h+1+isqrt(h*h-n-1)
l=upper(a-1);v=lower(a+K)
print('distances left right',t-l,v-t,'excluded',v-l-1,'fraction log2',log2(v-l-1)-log2(u-r),'diagonal gap log2',log2(lower(r+1+K)-r),flush=True)
getcontext().prec=70
lnu=Z(u).ln();lnlo=Z(n).ln()-lnu
slopes=[]; tested=0
for M in range(3,2049):
    d=-M
    if d%4==1:x=d
    elif d%4==0 and (d//4)%4 in (2,3):x=d//4
    else:continue
    if not mobius(abs(x)) or kronecker_symbol(d,n)!=-1:continue
    tested+=1
    cl=0
    for A in range(1,isqrt(M//3)+1):
        for B in range(-A,A+1):
            if (B*B+M)%(4*A): continue
            C=(B*B+M)//(4*A)
            if A>C or (B<0 and (A==C or A==-B)) or gcd(gcd(A,abs(B)),C)!=1:continue
            cl+=1
    mult=Z(4*cl)/Z({3:6,4:4}.get(M,2))
    lo,hi=mult*lnlo,mult*lnu
    if round(lo)==round(hi) and min(abs(z-(Z(round(z)) + s)) for z in (lo,hi) for s in (Z('.5'),Z('-.5'))) > Z('1e-50'):
        slopes.append((d,round(lo)))
print('eligible',tested,'certified derivative readings',len(slopes),slopes[:20])
