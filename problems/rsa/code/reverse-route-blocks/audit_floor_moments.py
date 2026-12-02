#!/usr/bin/env python3
"""Fixed bounded moment audit and arbitrary-precision primitive checks.
Public byline: Dom the Developer. No integer-factorization target accepted.
"""
from pathlib import Path
import argparse,hashlib,json,random,statistics,time
from dataclasses import asdict
from floor_moments import Work,floor_moments,rectangle_moments,unique_rectangle_point
HERE=Path(__file__).resolve().parent
DEFAULT_OUTPUT=HERE.parents[1]/'artifacts/reverse-route-blocks/moments/floor-moments-audit.json'
# A separate ordinary floor-sum implementation is the large-case reference.
from affine_count import floor_sum,rectangle_count

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=DEFAULT_OUTPUT)
    args=parser.parse_args()
    floor_cases=rect_cases=singleton_cases=0
    for m in range(1,12):
        for n in range(12):
            for a in range(-12,13):
                for b in range(-12,13):
                    f=[(a*i+b)//m for i in range(n)]
                    want=(sum(f),sum(i*x for i,x in enumerate(f)),sum(x*x for x in f))
                    assert floor_moments(n,m,a,b)==want
                    floor_cases+=1
    for m in range(1,8):
        intervals=[(l,r)for l in range(m+1)for r in range(l,m+1)]
        for A in range(m):
            for B in range(m):
                for l,r in intervals:
                    for s,t in intervals:
                        hits=[u for u in range(l,r)if s<=(A+B*u)%m<t]
                        assert rectangle_moments(m,A,B,l,r,s,t)==(len(hits),sum(hits))
                        rect_cases+=1
                        if len(hits)==1:
                            assert unique_rectangle_point(m,A,B,l,r,s,t)==(hits[0],(A+B*hits[0])%m)
                            singleton_cases+=1
    rng=random.Random(2026120213); rows=[]
    for bits in [16,64,256,512,1024,2048,4096]:
        M=1<<bits;timings=[];rounds=[];dig=hashlib.sha256();checks=0
        for _ in range(4):
            A=rng.randrange(M);B=rng.randrange(M)|1;s=rng.randrange(M);t=rng.randrange(s+1,M+1)
            inv=pow(B,-1,M);n=t-s
            # Full horizontal period: each vertical value occurs exactly once.
            want_sum=inv*(n*s+n*(n-1)//2-A*n)-M*floor_sum(n,M,inv,inv*(s-A))
            C,W=rectangle_moments(M,A,B,0,M,s,t)
            assert (C,W)==(n,want_sum); checks+=1
            # A single vertical value has an independently known inverse coordinate.
            v=rng.randrange(M);u=inv*(v-A)%M
            l=max(0,u-M//8);r=min(M,u+M//8+1)
            work=Work();start=time.perf_counter_ns()
            point=unique_rectangle_point(M,A,B,l,r,v,v+1,work)
            timings.append(time.perf_counter_ns()-start);rounds.append(work.euclidean_rounds)
            assert point==(u,v);checks+=1
            middle=(l+r)//2
            x=rectangle_moments(M,A,B,l,middle,v,v+1);y=rectangle_moments(M,A,B,middle,r,v,v+1)
            assert (x[0]+y[0],x[1]+y[1])==(1,u);checks+=1
            assert rectangle_count(M,A,B,l,r,v,v+1)==1;checks+=1
            dig.update(json.dumps([bits,A,B,l,r,v,u]).encode())
        rows.append({'modulus_log2':bits,'cases':4,'checks':checks,'input_sha256':dig.hexdigest(),
                     'unique_extraction_median_ms':statistics.median(timings)/1e6,
                     'max_combined_euclidean_rounds':max(rounds),'all_verified':True})
        print(json.dumps(rows[-1]),flush=True)
    result={'public_byline':'Dom the Developer','all_verified':True,
            'exhaustive_signed_floor_cases':floor_cases,'complete_rectangle_cases':rect_cases,
            'singleton_recoveries':singleton_cases,'large_cases':sum(r['cases']for r in rows),
            'large_checks':sum(r['checks']for r in rows),'rows':rows,
            'source_sha256':hashlib.sha256((HERE/'floor_moments.py').read_bytes()).hexdigest(),
            'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'counter_source_sha256':hashlib.sha256((HERE/'affine_count.py').read_bytes()).hexdigest(),
            'scope':'Exact affine modular graph moments and singleton extraction. The graph coefficients and rectangle are inputs; no factor selection from N alone.',
            'complexity':'O(b) Euclidean rounds; conservative O(b^3) bit work with schoolbook arithmetic, O(b^2) stack bits in this implementation for b-bit canonical parameters.'}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items()if k!='rows'},indent=2))
if __name__=='__main__':main()
