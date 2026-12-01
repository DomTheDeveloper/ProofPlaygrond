from sympy import nextprime, isprime
from math import isqrt
import random
random.seed(3)
def R_ell(N,ell):
    Nm=N%ell; return [S for S in range(ell) if ((S*S-4*Nm)%ell==0 or pow((S*S-4*Nm)%ell,(ell-1)//2,ell)==1)]
def balanced(bits):
    base=1<<((bits-1)//2)
    while True:
        q=nextprime(random.randint(int(base*0.72),int(base*0.96)))
        p=nextprime(random.randint(q+1,2*q-2))
        if q<p<2*q and isprime(p): return p*q,p,q
def interval(N):
    L=isqrt(4*N)
    while L*L<4*N:L+=1
    return L,isqrt(9*N//2)
def is_sq(n):
    r=isqrt(n) if n>=0 else -1;return n>=0 and r*r==n
FILT=[3,5,7,11,13,17,19,23]       # modest set keeps tables small
def mitm(N,primes):
    L,U=interval(N)
    mods=[4]+[p for p in primes if N%p!=0]
    allowed=[[(N+1)%4]]+[R_ell(N,p) for p in primes if N%p!=0]
    order=sorted(range(len(mods)),key=lambda i:-mods[i]); A=[];B=[];pa=pb=1
    for i in order:
        if pa<=pb:A.append(i);pa*=mods[i]
        else:B.append(i);pb*=mods[i]
    def build(side):
        M=1;res=[0]
        for i in side:
            m=mods[i];nr=[];Minv=pow(M%m,-1,m)
            for r in res:
                for a in allowed[i]: nr.append(r+M*(((a-r)%m*Minv)%m))
            M*=m;res=nr
        return M,res
    MA,rA=build(A);MB,rB=build(B);peak=max(len(rA),len(rB));rBset=set(rB)
    for ra in rA:
        s=L+((ra-L)%MA)
        while s<=U:
            if s%MB in rBset and is_sq(s*s-4*N):
                r=isqrt(s*s-4*N);return ((s+r)//2,(s-r)//2),peak
            s+=MA
    return None,peak
print("MITM correctness (residue meet-in-the-middle actually returns the factors):")
for b in [28,36,44]:
    N,p,q=balanced(b);res,peak=mitm(N,FILT)
    print(f"  {b}-bit: mitm->{tuple(sorted(res,reverse=True))}  true {(p,q)}  peak-table {peak}  correct={res and set(res)=={p,q}}")
