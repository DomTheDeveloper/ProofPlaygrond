"""N-only ablation. Optional stdin fixture lines 'bits q p' for big cases."""
from collections import Counter
from math import isqrt
from random import Random
from time import perf_counter
import sys
from sympy import integer_nthroot, nextprime
from boxing import intersect_box, ceil_div

STAGES=('geo','slope_a','slope_b','marginal','shared','boxed',
        'deferred','unresolved','enumerated','pair_tests','square_tests')

def audit():
    count=0
    for n in range(9,1200):
        end=isqrt(n)
        for low in range(max(2,end-6),end+1):
            for high in range(low,end+1):
                want=[v for v in range(low,high+1) if n%v==0]
                got=intersect_box(n,low,high,cap=32)
                if want:
                    assert all(got[k] for k in STAGES[:6]),(n,low,high,got)
                if not got['unresolved']:
                    assert want==got['factors'],(n,low,high,got,want)
                count+=1
    return count

def fixtures():
    rng=Random(346)
    for bits in [24,32,40]:
        for _ in range(12):
            while True:
                m=bits//2
                q,p=sorted(int(nextprime((1<<(m-1))|rng.getrandbits(m-1))) for _ in range(2))
                if q<p and p.bit_length()==m and (p*q).bit_length()==bits:
                    yield bits,q,p
                    break

def measure(rows,max_boxes=None):
    metrics={}
    for bits,q,p in rows:
        n=q*p
        m=bits//2
        low=ceil_div(n,(1<<m)-1)
        high=isqrt(n)
        # Wider than the one-square guarantee so there are multiple projection candidates.
        step=4*int(integer_nthroot(n,6)[0])
        total=(high-low)//step+1
        if max_boxes is None or total<=max_boxes:
            ids=range(total)
        else:
            # Evenly spaced deterministic public boxes, including both endpoints.
            ids=[i*(total-1)//(max_boxes-1) for i in range(max_boxes)]
        cnt=metrics.setdefault(bits,Counter())
        start=perf_counter()
        for i in ids:
            l=low+i*step
            u=min(high,l+step-1)
            result=intersect_box(n,l,u)
            cnt['boxes']+=1
            cnt.update({k:int(result[k]) for k in STAGES})
            inside=l<=q<=u
            if inside:
                assert result['boxed']
            if not result['unresolved']:
                assert result['factors']==([q] if inside else [])
            cnt['true']+=int(inside)
            cnt['found']+=len(result['factors'])
        cnt['seconds']+=perf_counter()-start
    for bits,cnt in metrics.items():
        print(bits, {k:round(cnt[k],3) for k in ('boxes',*STAGES,'true','found','seconds')}, flush=True)

if __name__=='__main__':
    print('small exhaustive boxes',audit(),flush=True)
    measure(fixtures())
    measure([tuple(map(int,line.split())) for line in sys.stdin],max_boxes=32)
