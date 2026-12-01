import numpy as np
from sympy import nextprime, isprime, prime
from math import isqrt, gcd, log2, log, prod
import random
random.seed(11)

def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def chi(N,ell): return legendre(N%ell,ell)

def balanced(bits):
    base=1<<((bits-1)//2)
    while True:
        q=nextprime(random.randint(int(base*0.72),int(base*0.96)))
        p=nextprime(random.randint(q+1,2*q-2))
        if q<p<2*q and isprime(p): return p*q,p,q
def Wwidth(N):
    L=isqrt(4*N)
    while L*L<4*N:L+=1
    return isqrt(9*N//2)-L+1

print("="*100)
print("TASK 1 (the wall): primes needed so modulus M > W, and the CRT-class count |R_M| you must then enumerate")
print("="*100)
print(f"{'bits':>5} {'log2 W':>8} {'k primes':>9} {'largest ell':>12} {'log2 M':>9} {'log2|R_M| (classes)':>20} {'log2 MITM mem':>14} {'exp.surv':>9}")
rows=[]
for b in [32,48,64,96,128,160,192,256]:
    N,p,q=balanced(b); W=Wwidth(N); logW=log2(W)
    M=1; logM=0.0; log_RM=0.0; k=0; last=0; dens=0.0
    i=2
    # add odd primes until M > W
    while logM<=logW:
        ell=prime(i); i+=1
        if N%ell==0: continue
        k+=1; last=ell
        c=chi(N,ell)
        size=(ell+c)//2               # |R_ell|
        M*=ell; logM+=log2(ell)
        log_RM+=log2(size)
    expsurv = W * (2.0**(log_RM-logM))   # W * |R_M|/M
    print(f"{N.bit_length():>5} {logW:>8.1f} {k:>9} {last:>12} {logM:>9.1f} {log_RM:>20.1f} {log_RM/2:>14.1f} {expsurv:>9.2e}")
    rows.append((N.bit_length(),logW,k,logM,log_RM))

# ---- extrapolate to RSA-2048 using the empirical slope ----
import numpy as np
bsz=np.array([r[0] for r in rows]); lRM=np.array([r[4] for r in rows])
A=np.polyfit(bsz,lRM,1)
pred2048=np.polyval(A,2048)
print("\nExtrapolation of log2|R_M| (classes to enumerate at the point M just exceeds W):")
print(f"  linear fit log2|R_M| ~= {A[0]:.3f}*bits + {A[1]:.1f}")
print(f"  at bits=2048  ->  |R_M| ~= 2^{pred2048:.0f}   (MITM memory ~ 2^{pred2048/2:.0f})")
print(f"  compare: interval width W ~ 2^{2048/2-3:.0f}")
