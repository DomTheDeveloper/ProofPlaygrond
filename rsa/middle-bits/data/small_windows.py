"""Enumerate distinct equal-width primes, retaining only products with twice the natural width."""
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
def population(w):
    primes=[n for n in range(2**(w-1),2**w) if all(n%d for d in range(2,isqrt(n)+1))]
    base,joint=defaultdict(Counter),defaultdict(Counter)
    for q,p in combinations(primes,2):
        n=q*p
        if n.bit_length()!=2*w: continue
        h=n>>(2*w-3)
        window=n>>(w-1)&3
        label=p>>(w-3)
        base[h][label]+=1
        joint[h,window][label]+=1
    return (w,sum(c.total() for c in base.values()),sum(max(c.values()) for c in base.values()),
            sum(max(c.values()) for c in joint.values()))
if __name__=="__main__":
    print("width,pairs,head_hits,joint_hits")
    for w in range(6,13): print(*population(w),sep=",")
