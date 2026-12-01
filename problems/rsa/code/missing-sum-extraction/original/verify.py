from sympy import nextprime, isprime, totient, lcm
from math import gcd, isqrt
import random

def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1

# ---- 1. check phi = lambda * gcd(N-1, lambda) ; s = N+1 - phi ----
ok=True
for _ in range(2000):
    p=nextprime(random.randint(5,5000)); q=nextprime(random.randint(5,5000))
    if p==q: continue
    N=p*q; phi=(p-1)*(q-1); lam=lcm(p-1,q-1); g=gcd(N-1,lam)
    if phi != lam*g: ok=False; print("phi id FAIL",p,q)
    if (p+q) != N+1-phi: ok=False
print("phi = lambda*gcd(N-1,lambda) and s=N+1-phi :", ok)

# ---- 2. check |R_ell(N)| = (ell + chi)/2 and that true s in R_ell ----
def R_ell(N,ell):
    Nm=N%ell; out=set()
    for S in range(ell):
        d=(S*S-4*Nm)%ell
        if d==0 or pow(d,(ell-1)//2,ell)==1: out.add(S)
    return out
ok2=True; ok3=True
for _ in range(400):
    p=nextprime(random.randint(5,3000)); q=nextprime(random.randint(5,3000))
    if p==q: continue
    N=p*q; s=p+q
    for ell in [3,5,7,11,13,17,19,23]:
        if N%ell==0: continue
        R=R_ell(N,ell)
        if len(R)!=(ell+legendre(N,ell))//2: ok2=False
        if s%ell not in R: ok3=False
print("|R_ell| = (ell+chi)/2 :", ok2)
print("true s always in R_ell :", ok3)

# ---- 3. s = N+1 mod 4, and N=2 mod 3 => s=0 mod 3 ----
ok4=True; ok5=True
for _ in range(4000):
    p=nextprime(random.randint(5,9000)); q=nextprime(random.randint(5,9000))
    if p==q or p==2 or q==2: continue
    N=p*q; s=p+q
    if s%4 != (N+1)%4: ok4=False
    if N%3==2 and s%3!=0: ok5=False
print("s = N+1 mod 4 :", ok4)
print("N=2 mod3 => s=0 mod3 :", ok5)

# ---- 4. worked example N=10403 ----
N=10403; L=isqrt(4*N); U=isqrt(9*N//2)
cand=[s for s in range(L,U+1) if s%4==(N+1)%4 and (N%3!=2 or s%3==0)]
print("N=10403 interval [%d,%d], survivors after mod4,mod3:"%(L,U), cand)
for s in cand:
    D=s*s-4*N; r=isqrt(D)
    if r*r==D: print("   s=%d -> p=%d q=%d"%(s,(s+r)//2,(s-r)//2))
