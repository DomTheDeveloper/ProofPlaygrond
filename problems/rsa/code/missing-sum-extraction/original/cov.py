import numpy as np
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
FILT=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
print("TASK 3: true s survives filters computed from N ALONE, and exact-test counts (numpy sieve)")
for b,trials in [(36,120),(44,60),(50,30)]:
    survived=0; tests_list=[]
    for _ in range(trials):
        N,p,q=balanced(b); s_true=p+q; L,U=interval(N)
        s=np.arange(L,U+1,dtype=np.int64)
        mask=(s&3)==((N+1)&3)
        for ell in FILT:
            if N%ell==0: continue
            tbl=np.zeros(ell,bool)
            for a in R_ell(N,ell): tbl[a]=True
            mask&=tbl[s%ell]
        surv=s[mask]
        if s_true in surv: survived+=1
        tests_list.append(int(np.searchsorted(surv,s_true)+1))  # position of true s among survivors
    ts=sorted(tests_list)
    print(f"  {b}-bit: true s survived {survived}/{trials} | exact-tests among survivors: "
          f"min {ts[0]}, median {ts[len(ts)//2]}, max {ts[-1]}")
