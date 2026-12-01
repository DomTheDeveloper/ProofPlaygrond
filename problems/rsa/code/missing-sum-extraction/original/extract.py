import numpy as np
from sympy import nextprime, isprime
from math import isqrt, gcd, log2
import time, random, bisect
random.seed(7)

def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1

def R_ell(N,ell):
    """Allowed residues S mod ell with S^2-4N a square or 0. Computed from N ALONE."""
    Nm=N%ell; out=[]
    for S in range(ell):
        d=(S*S-4*Nm)%ell
        if d==0 or pow(d,(ell-1)//2,ell)==1: out.append(S)
    return out

ODD_PRIMES=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

def balanced(bits):
    base=1<<((bits-1)//2)
    while True:
        q=nextprime(random.randint(int(base*0.72),int(base*0.96)))
        p=nextprime(random.randint(q+1,2*q-2))
        if q<p<2*q and isprime(p):
            return p*q,p,q

def close(bits):
    base=1<<((bits-1)//2)
    while True:
        q=nextprime(random.randint(int(base*0.80),int(base*0.98)))
        p=nextprime(q+1)
        if q<p<2*q: return p*q,p,q

def is_sq(n):
    if n<0: return False
    r=isqrt(n); return r*r==n

def interval(N):
    L=isqrt(4*N)
    while L*L<4*N: L+=1
    U=isqrt(9*N//2)
    return L,U

def sieve_strategy(N, filt_primes):
    """Segmented interval sieve. Everything derived from N only."""
    L,U=interval(N)
    W=U-L+1
    s=np.arange(L,U+1,dtype=np.int64)
    mask=( (s & 3) == (N+1)&3 )          # s = N+1 mod 4
    counts=[("raw",W),("mod4",int(mask.sum()))]
    for ell in filt_primes:
        if N%ell==0: continue
        allowed=R_ell(N,ell)
        tbl=np.zeros(ell,dtype=bool)
        for a in allowed: tbl[a]=True
        mask &= tbl[(s%ell)]
    survivors=s[mask]
    # exact discriminant tests on survivors
    found=None; tests=0
    for cand in survivors.tolist():
        tests+=1
        D=cand*cand-4*N
        if is_sq(D):
            r=isqrt(D); found=((cand+r)//2,(cand-r)//2); break
    return W, int(mask.sum()), tests, found

def baseline_fermat(N):
    """Plain Fermat over the certified balanced interval: test every s, count visits."""
    L,U=interval(N); tgt4=(N+1)&3; visits=0
    for cand in range(L,U+1):
        if (cand&3)!=tgt4: continue   # even a naive solver uses the free mod4 parity
        visits+=1
        D=cand*cand-4*N
        if is_sq(D):
            r=isqrt(D); return visits,((cand+r)//2,(cand-r)//2)
    return visits,None

def mitm_strategy(N, filt_primes):
    """Residue meet-in-the-middle: split filter primes into two halves, build allowed
       CRT residues on each half, join by the interval constraint. Returns survivor count
       and peak table size (memory proxy)."""
    L,U=interval(N)
    primes=[p for p in filt_primes if N%p!=0]
    # include the mod-4 constraint as a 'prime' power
    mods=[4]+primes
    allowed=[ [ (N+1)&3 ] ]+[ R_ell(N,p) for p in primes ]
    # greedily split to balance product sizes
    order=sorted(range(len(mods)), key=lambda i:-mods[i])
    A,B=[],[]; pa=pb=1
    for i in order:
        if pa<=pb: A.append(i); pa*=mods[i]
        else: B.append(i); pb*=mods[i]
    def build(side):
        M=1; res=[0]
        for i in side:
            m=mods[i]; newres=[]
            # CRT combine current res (mod M) with allowed[i] (mod m)
            g=gcd(M,m)
            if g!=1:  # mods here are pairwise coprime except possible 2 vs ... 4 is fine, primes odd distinct
                pass
            Minv=pow(M%m, -1, m) if M%m!=0 else None
            for r in res:
                for a in allowed[i]:
                    # solve x = r mod M, x = a mod m
                    t=( (a-r)%m * Minv )%m
                    newres.append(r+M*t)
            M*=m; res=newres
        return M,res
    MA,rA=build(A); MB,rB=build(B)
    peak=max(len(rA),len(rB))
    # join: for each ra in rA, need s in [L,U], s=ra mod MA, s=rb mod MB for some rb
    # s = ra + MA*t ; s mod MB in set(rB); and L<=s<=U
    rBset=set(rB)
    M=MA*MB; Minv=pow(MA%MB,-1,MB)
    survivors=0; found=None
    for ra in rA:
        # smallest s>=L with s=ra mod MA
        base=L + ((ra-L)%MA)
        t=0
        s=base
        while s<=U:
            if (s%MB) in rBset:
                survivors+=1
                D=s*s-4*N
                if is_sq(D):
                    r=isqrt(D); found=((s+r)//2,(s-r)//2)
            s+=MA
    return survivors, peak, found

print("="*96)
print("TASK 1 + 4: extraction strategies across bit sizes and factor geometries")
print("="*96)
FILT=[p for p in ODD_PRIMES if p<=97]   # primes up to 97
for geom,gen,sizes in [("BALANCED",balanced,[24,28,32,36,40,44,48]),
                       ("CLOSE",close,[24,32,40,48])]:
    print(f"\n--- geometry: {geom} ; filter primes 3..97 ---")
    print(f"{'bits':>4} {'W(interval)':>14} {'aft mod4':>10} {'aft filt':>10} {'exact tests':>12} {'fermat visits':>14} {'ok':>4}")
    for b in sizes:
        N,p,q=gen(b)
        W,surv,tests,found=sieve_strategy(N,FILT)
        fv,ff=baseline_fermat(N)
        ok = (found and set(found)=={p,q})
        print(f"{N.bit_length():>4} {W:>14,} {'':>10} {surv:>10,} {tests:>12,} {fv:>14,} {str(bool(ok)):>4}")
