from collections import defaultdict,Counter
from math import isqrt
import numpy as np


def cover_interval(base,stop,first,last):
    """Canonical segment-tree cover of the half-open integer interval, returning (level, left, right)."""
    leaves=stop-base
    left,right=leaves+first-base,leaves+last-base
    size=1
    nodes=[]
    while left<right:
        if left&1:
            nodes.append((size,base+left*size-leaves,base+(left+1)*size-leaves))
            left+=1
        if right&1:
            right-=1
            nodes.append((size,base+right*size-leaves,base+(right+1)*size-leaves))
        left//=2;right//=2;size*=2
    return nodes


def verify_lemmas():
    # Test random and complete subsets, and compare the entire labeled product distribution.
    rng=np.random.default_rng(100991)
    nchecks=0
    for w,h,t,k,b in ((5,3,3,2,3),(7,4,3,3,5),(9,4,4,5,4)):
        X=1<<(w-1)
        prime=[p for p in range(X,2*X) if all(p%r for r in range(2,isqrt(p)+1))]
        for subset in (prime, sorted(rng.choice(np.arange(X,2*X),min(91,X//2),replace=False))):
            direct=Counter()
            for p in subset:
                for q in subset:
                    n=int(p*q)
                    if q<p and n.bit_length()==2*w:
                        direct[(n>>(2*w-h),int(p)>>(w-t),(n>>k)% (1<<b))]+=1
            via=Counter()
            for head in range(1<<(h-1),1<<h):
                cols=defaultdict(list)
                lo,hi=head<<(2*w-h),(head+1)<<(2*w-h)
                for p in subset:
                    p=int(p)
                    a=max(X,(lo+p-1)//p)
                    z=min(2*X,p,(hi+p-1)//p)
                    if a>=z:continue
                    nodes=cover_interval(X,2*X,a,z)
                    assert sum(r-l for _,l,r in nodes)==z-a
                    assert max(Counter(size for size,_,_ in nodes).values())<=2
                    assert sorted(i for _,l,r in nodes for i in range(l,r))==list(range(a,z))
                    for key in nodes: cols[(p>>(w-t),*key)].append(p)
                for (label,_,l,r),rows in cols.items():
                    qs=[q for q in subset if l<=q<r]
                    for p in rows:
                        for q in qs:
                            via[(head,label,(int(p*q)>>k)%(1<<b))]+=1
            assert direct==via
            nchecks+=1
    for k,b in [(1,3),(4,3),(6,5)]:
        M=1<<(k+b);K=1<<b; z=np.arange(M)
        for lam in range(1,K):
            f=np.exp(2j*np.pi*lam*(z>>k)/K)
            coef=np.fft.fft(f)/M
            outside=(np.arange(M)%K)!=lam
            assert abs(coef[outside]).max()<1e-12
            assert abs(coef).sum()<=k+3
            support=np.arange(lam,M,K)
            expected=np.exp(-2j*np.pi*support[:,None]*np.arange(1<<k)/M).mean(axis=1)
            assert np.max(abs(coef[support]-expected))<2e-12
        # Per-rectangle total variation and the unnormalized Parseval bound.
        A=rng.choice(np.arange(2,256),size=50,replace=False)
        B=rng.choice(np.arange(30,280),size=75,replace=False)
        W=((A[:,None]*B%M)>>k).ravel()
        counts=np.bincount(W,minlength=K)
        l1=.5*abs(counts-counts.sum()/K).sum()
        rhs=.5*np.sqrt(np.sum(abs(np.fft.fft(counts)[1:])**2))
        assert l1<=rhs+1e-8
    print(f'Exact counts matched the dyadic representation on {nchecks} populations. Fourier support, coefficients, norms and the finite ceiling checks passed.')
