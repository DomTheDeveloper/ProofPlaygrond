"""Correctness checks for the optional higher-prime-power streaming prefixes."""
from pathlib import Path
from math import isqrt,prod
import argparse
import hashlib
import json
import random
import sys


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[4])
    parser.add_argument('--output',type=Path,default=Path(__file__).resolve().parents[2]/'artifacts/missing-sum-extraction/reviews/independent_higher_review.json')
    args=parser.parse_args()
    code=args.repo/'problems/rsa/code/atlas-maps'
    sys.path.insert(0,str(code))
    from sum_extraction import StreamingIndex,extract_sum
    from power_congruences import dyadic_half_sum
    rng=random.Random(581602)
    report=dict(layout_windows=0,scalar_positions=0,higher_chosen=0,
                budget_queries=0,large_known_pair_queries=0)
    for d,t,width,cap in [(5,2,1,1),(7,5,3,16),(10,5,17,256),(16,8,7,256)]:
        idx=StreamingIndex((3,5,7,11),width=width,max_lanes=cap,
                           dyadic_bits=d,triadic_power=t)
        qr=[(p*p,{x*x%(p*p) for x in range(p*p)}) for p in idx.primes]
        for _ in range(80):
            n=rng.randrange(101,20000)|1
            lo=rng.randrange(0,100)
            hi=lo+rng.randrange(20,500)
            blocks,cells,step,lanes,used=idx.layout(n,lo,hi)
            baseline=idx.base.layout(n,lo,hi)
            assert (blocks,cells)<=baseline[:2]
            report['higher_chosen']+=step!=baseline[2]
            R=idx.base.prime_period//prod(p*p for p in used)
            inv=pow(step,-1,R)
            prep=idx.base.screen.prepare(n%R*inv*inv%R,omit=used,include_dyadic=False)
            actual=[]
            for first,count in lanes:
                for j in range(0,count,width):
                    size=min(width,count-j)
                    mask=idx.base.screen.block(prep,first*inv%R+j,size)
                    actual.extend(first+step*(j+i) for i in range(size) if mask&(1<<i))
            aset=set(actual)
            base_set={a for a in range(lo,hi+1) if dyadic_half_sum(n,a)
                      and all((a*a-n)%m in flags for m,flags in qr)}
            assert aset<=base_set, (d,t,width,cap,n,lo,hi,step)
            for a in range(lo,hi+1):
                z=a*a-n
                if z>=0 and isqrt(z)**2==z:
                    assert a in aset, (d,t,width,cap,n,lo,hi,a,step)
            report['layout_windows']+=1
            report['scalar_positions']+=hi-lo+1
            low,high=2*lo-1,2*hi+1
            splits=[(v,n//v) for v in range(2,isqrt(n)+1)
                    if n%v==0 and low<=v+n//v<=high]
            for budget,squares in [(0,0),(1,0),(2,1),(6,3),(None,None)]:
                out=extract_sum(n,low,high,shared=idx,max_blocks=budget,
                                max_squares=squares,warmup_blocks=0)
                if out['pair']:
                    assert tuple(out['pair']) in splits, (out,splits)
                else:
                    assert not any(sum(pq)<=int(out['covered_sum_through']) for pq in splits), (out,splits)
                    if out['status']=='exhausted':
                        assert not splits, (out,splits)
                report['budget_queries']+=1
        for bits in [128,512,1024,2048]:
            q=(1<<(bits//2))+51
            p=q+4
            n,s=p*q,p+q
            out=extract_sum(n,s-2,s+2,shared=idx,max_blocks=None,
                            max_squares=None,warmup_blocks=0)
            assert out['pair'] and out['pair'][0]*out['pair'][1]==n, out
            report['large_known_pair_queries']+=1
    report.update(source_sha256=hashlib.sha256((code/'sum_extraction.py').read_bytes()).hexdigest(),
                  status='passed')
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
