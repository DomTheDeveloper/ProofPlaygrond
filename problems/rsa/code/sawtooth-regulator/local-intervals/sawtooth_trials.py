"""Test the actual factor bracket, dyadic cuts, and rational tangent intervals."""

from collections import Counter
from hashlib import sha256
from math import gcd,isqrt
from pathlib import Path
import argparse,json
from center import primes_through
from factor_blocks import farey_unit, membership, tangent
from norm3 import sixth_root


def checks():
    total=positive=tangents=0
    for n in range(65,6000):
        lo=isqrt(n-1)+1
        hi=min(n-1,3*lo+2)
        expected={p for p in range(lo,hi+1) if n%p==0}
        v=sixth_root(n); width=2*(v//2)+1
        for start in range(lo,hi+1,width):
            end=min(hi,start+width-1)
            found,_,_,_=membership(n,start,end,v)
            assert set(p for p,_ in found)=={p for p in expected if start<=p<=end}
            total+=1
            positive+=int(bool(found))
        for u,v in [(1,1),(1,2),(2,3),(3,5),(1,7)]:
            a,b,f=tangent(n,u,v,3,lo,hi)
            assert set(p for p,_ in f)=={p for p in expected if a<=p<=b}
            tangents+=1
    return dict(inputs=6000-65,blocks=total,positive=positive,tangent_windows=tangents)


def run(n, order=2048,levels=8,depth=12):
    lo=isqrt(n-1)+1; hi=(1<<1024)-1
    assert n.bit_length()==2048 and lo<hi and hi<=n//(1<<1023)
    v6=sixth_root(n);half=v6//2
    digest=sha256(); count=total=0; hits=[]; last=None; lower_edge=None
    # Ascending u/v gives decreasing centers in p.
    for u,v in farey_unit(order):
        if not u or u*hi*hi<v*n:
            continue
        a,b,points=tangent(n,u,v,levels,lo,hi)
        if a>b:continue
        assert last is None or b<last
        digest.update(f'{u} {v} {a} {b}\n'.encode())
        count+=1; total+=b-a+1; hits.extend(points); last=a
        if (u,v)==(1,1):lower_edge=(a,b)
    addresses=[(lo,hi,'')]; samples=[]; treehits=[]; tally=Counter(); intervals=[]
    for level in range(depth):
        children=[]
        for a,b,label in addresses:
            mid=(a+b)//2
            points,levels_used,u,v=membership(n,mid-half,mid+half,v6)
            tally[levels_used]+=1; treehits.extend(points); intervals.append((mid-half,mid+half))
            if level < 2:samples.append(dict(address=label or 'root',midpoint=str(mid),
                lower=str(mid-half),upper=str(mid+half),u=str(u),v=str(v),levels=levels_used,points=points))
            children.extend(((a,mid,label+'L'),(mid+1,b,label+'R')))
        addresses=children
    intervals.sort()
    assert all(a[1]<b[0] for a,b in zip(intervals,intervals[1:]))
    points,k,_,_=membership(n,hi-2*half,hi,v6)
    return dict(n=str(n),domain=[str(lo),str(hi)], initial_left_half_width=str((hi-lo)//2+1),
                test_block_width=str(2*half+1),tangent_order=order, levels_per_tangent=levels,
                disjoint_tangent_windows=count,tangent_levels=count*levels,tangent_x_coverage=str(total),
                tangent_digest=digest.hexdigest(),tangent_hits=hits,
                lower_edge=[str(a) for a in lower_edge],upper_edge=[str(hi-2*half),str(hi)],
                upper_edge_points=points,upper_edge_levels=k,dyadic_depth=depth,dyadic_windows=len(intervals),
                dyadic_histogram=tally,dyadic_x_coverage=str(len(intervals)*(2*half+1)),dyadic_hits=treehits,
                examples=samples)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['small','target'])
    mode=parser.parse_args().mode
    obj=checks() if mode=='small' else run(int(json.loads(Path(__file__).with_name('number-15.json').read_text())['n']))
    print(json.dumps(obj,indent=2))
