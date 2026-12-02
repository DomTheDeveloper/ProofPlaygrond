#!/usr/bin/env python3
"""Complete fixed small-domain N-only controls for affine-block box search.
By Dom the Developer. No target arguments, no large-target recovery API.
"""
from pathlib import Path
from math import isqrt
import argparse,hashlib,json,statistics,time
HERE=Path(__file__).resolve().parent
DEFAULT_OUTPUT=HERE.parents[1]/'artifacts/reverse-route-blocks/toy/n-only-box-audit.json'
from affine_count import rectangle_count
from affine_minimum import first_rectangle_witness

def ceildiv(x,y):return -((-x)//y)

def recover_bounded(N):
    if not 15<=N<(1<<20) or N%2==0:
        raise ValueError('This control accepts only its fixed odd toy domain below 2^20')
    n=(N.bit_length()+1)//2;M=1<<((n+1)//2)
    lo=1<<(n-1);hi=(1<<n)-1;qh=min(isqrt(N),hi)
    work=dict(prefix_capacity=M//2,prefixes_built=0,boxes=0,count_queries=0,
              witness_queries=0,exact_product_checks=0,false_modular_candidates=0)
    for a in range(1,M,2):
        work['prefixes_built']+=1
        inverse=pow(a,-1,M);b=N*inverse%M;c=(N-a*b)//M
        A=inverse*c%M;B=-inverse*b%M
        ul=max(0,ceildiv(lo-a,M));ur=min(M,(qh-a)//M+1)
        vl=max(0,ceildiv(max(lo,ceildiv(N,qh))-b,M));vr=min(M,(hi-b)//M+1)
        stack=[(ul,ur,vl,vr)]
        while stack:
            l,r,s,t=stack.pop();work['boxes']+=1
            if l>=r or s>=t:continue
            low=(a+M*l)*(b+M*s);high=(a+M*(r-1))*(b+M*(t-1))
            if not low<=N<=high:continue
            work['count_queries']+=1
            count=rectangle_count(M,A,B,l,r,s,t)
            if count==0:continue
            if count==1:
                work['witness_queries']+=1
                uv=first_rectangle_witness(M,A,B,l,r,s,t)
                assert uv is not None
                u,v=uv;q=a+M*u;p=b+M*v
                work['exact_product_checks']+=1
                if p*q==N:return (p,q),work
                work['false_modular_candidates']+=1
                continue
            if r-l>=t-s:
                h=(l+r)//2;stack.extend([(h,r,s,t),(l,h,s,t)])
            else:
                h=(s+t)//2;stack.extend([(l,r,h,t),(l,r,s,h)])
    return None,work

def trial_bounded(N):
    n=(N.bit_length()+1)//2;checks=0
    for q in range((1<<(n-1))|1,isqrt(N)+1,2):
        checks+=1
        if N%q==0:return (N//q,q),checks
    return None,checks

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=DEFAULT_OUTPUT)
    args=parser.parse_args()
    sieve=bytearray(b'\1')*(1<<10);sieve[:2]=b'\0\0'
    for x in range(2,isqrt(len(sieve)-1)+1):
        if sieve[x]:sieve[x*x::x]=b'\0'*(((len(sieve)-1-x*x)//x)+1)
    rows=[];digest=hashlib.sha256();total=0
    for n in range(3,11):
        primes=[p for p in range(1<<(n-1),1<<n)if sieve[p]]
        case_work=[];times=[];baseline_times=[];checks=[]
        for j,q in enumerate(primes):
            for p in primes[j+1:]:
                N=p*q
                begin=time.perf_counter_ns();answer,w=recover_bounded(N);times.append(time.perf_counter_ns()-begin)
                begin=time.perf_counter_ns();baseline,c=trial_bounded(N);baseline_times.append(time.perf_counter_ns()-begin)
                assert answer==baseline==(p,q)
                case_work.append(w);checks.append(c);total+=1
                digest.update(f'{N},{p},{q}\n'.encode())
        row={'factor_bits':n,'product_bits_max':2*n,'cases':len(case_work),'all_recovered_from_N_only':True,
             'prefix_capacity':1<<((n+1)//2-1),'mean_prefixes_built':statistics.mean(w['prefixes_built']for w in case_work),
             'mean_count_queries':statistics.mean(w['count_queries']for w in case_work),
             'max_count_queries':max(w['count_queries']for w in case_work),
             'mean_exact_product_checks':statistics.mean(w['exact_product_checks']for w in case_work),
             'false_modular_candidates':sum(w['false_modular_candidates']for w in case_work),
             'mean_trial_quotient_checks':statistics.mean(checks),
             'box_search_median_us':statistics.median(times)/1000,
             'trial_median_us':statistics.median(baseline_times)/1000}
        rows.append(row);print(json.dumps(row),flush=True)
    report={'public_byline':'Dom the Developer','all_verified':True,'N_only_recoveries':total,
            'domain':'Every distinct pair of odd primes with the same n-bit length, n=3..10. The recovering function sees N only and derives n from its bit length.',
            'input_sha256':digest.hexdigest(),'rows':rows,
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'counter_source_sha256':hashlib.sha256((HERE/'affine_count.py').read_bytes()).hexdigest(),
            'witness_source_sha256':hashlib.sha256((HERE/'affine_minimum.py').read_bytes()).hexdigest(),
            'limitations':['The recovery control is capped below 2^20 and receives no external target argument.',
                'A compact rectangle kernel does not make the number of low-prefix classes polynomial.',
                'This implementation can build up to 2^(ceil(n/2)-1) low-prefix classes; this explicit capacity is exponential in factor bit length.',
                'Candidate product checks and rectangle queries are different operations; compare full recorded time, not only checks.',
                'No 4096-bit N-only factor recovery is tested or claimed.']}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'N_only_recoveries':total,'all_verified':True}))
if __name__=='__main__':main()
