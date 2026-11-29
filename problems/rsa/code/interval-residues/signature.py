"""Public group fingerprints and exact interval membership by baby steps and giant steps."""
from hashlib import shake_256
from math import gcd, isqrt


def sample_units(N, count=4):
    length=(N.bit_length()+7)//8
    seed=b"four public units, v1"+N.to_bytes(length,"big")
    out=[]
    i=0
    while len(out)<count:
        x=int.from_bytes(shake_256(seed+i.to_bytes(4,"big")).digest(length),"big")
        i+=1
        if 1<=x<N and gcd(x,N)==1:
            out.append(x)
    return out


def checkpoints(N):
    a=sample_units(N)
    return a, [pow(u,N+1,N) for u in a]


def balanced_sum_interval(N):
    return isqrt(4*N-1)+1, isqrt(9*N//2)


def interval_hit(N, bases, target, low, high):
    """Does the target occur at any exponent in the closed interval?
    A table stores the first matching baby exponent, including when powers repeat.
    """
    width = high-low+1
    if width <= 0:
        return False
    step = 1+isqrt(width-1)
    value = (1,) * len(bases)
    table = {}
    for j in range(step):
        table.setdefault(value,j)
        value = tuple(v*a%N for v,a in zip(value,bases))
    stride = tuple(pow(a,-step,N) for a in bases)
    giant = tuple(t*pow(a,-low,N)%N for t,a in zip(target,bases))
    for i in range((width+step-1)//step):
        j = table.get(giant)
        if j is not None and i*step+j<width:
            return True
        giant = tuple(v*a%N for v,a in zip(giant,stride))
    return False


def search_window(N, bases, target, low, high, step_limit):
    """Find the least matching exponent by exact public half-interval queries."""
    if high < low:
        return None, "", 0
    entries = isqrt(high-low)+1
    if entries > step_limit:
        raise ValueError(f"this interval needs {entries} baby entries before bisection")
    if not interval_hit(N,bases,target,low,high):
        return None, "", entries
    word = []
    while low<high:
        mid=(low+high)//2
        if interval_hit(N,bases,target,low,mid):
            high=mid
            word.append("L")
        else:
            low=mid+1
            word.append("R")
    return low,"".join(word),entries


def split_sum(N,step_limit=100000):
    if N<4:
        raise ValueError("expected N >= 4")
    bases,target=checkpoints(N)
    lo,hi=balanced_sum_interval(N)
    S,path,entries=search_window(N,bases,target,lo,hi,step_limit)
    if S is None or S*S<4*N:
        return None,path,entries
    delta=S*S-4*N
    root=isqrt(delta)
    if root*root==delta and (S-root)%2==0:
        factors=((S+root)//2,(S-root)//2)
        if 1<min(factors) and factors[0]*factors[1]==N:
            return factors,path,entries
    return None,path,entries
