#!/usr/bin/env python3
"""Exhaustive and large-width checks for direct affine rectangle witnesses.

Public byline: Dom the Developer.
"""
from dataclasses import asdict
import argparse
import hashlib
import json
from pathlib import Path
import platform
import random
import statistics
import time
from affine_count import rectangle_count
from affine_minimum import MinimumWork,minimum_witness,rectangle_witness,first_rectangle_witness

HERE=Path(__file__).resolve().parent


def small():
    minima=rectangles=0
    for m in range(1,25):
        for n in range(1,2*m+2):
            for a in range(-m,m+1):
                for b in range(-m,m+1):
                    values=[(a*i+b)%m for i in range(n)]
                    want=min(values)
                    work=MinimumWork()
                    got=minimum_witness(n,m,a,b,work)
                    assert got==(values.index(want),want)
                    assert work.modulus_descents<=m.bit_length()
                    minima+=1
    for M in range(1,9):
        intervals=[(l,r) for l in range(M+1) for r in range(l,M+1)]
        for A in range(M):
            for B in range(M):
                for l,r in intervals:
                    for s,t in intervals:
                        got=rectangle_witness(M,A,B,l,r,s,t)
                        expected=[(u,(A+B*u)%M) for u in range(l,r) if s<=(A+B*u)%M<t]
                        assert (got is None)==(not expected)
                        if expected:
                            assert got in expected
                            _,u,v=min(((v-s)%M,u,v) for u,v in expected)
                            assert got==(u,v)
                        first=first_rectangle_witness(M,A,B,l,r,s,t)
                        assert first==(expected[0] if expected else None)
                        rectangles+=1
    rng=random.Random(2026120204)
    for _ in range(10000):
        M=rng.randrange(1,65);A=rng.randrange(-1000,1001);B=rng.randrange(-1000,1001)
        l=rng.randrange(-100,101);r=l+rng.randrange(101)
        s=rng.randrange(M+1);t=rng.randrange(s,M+1)
        expected=[(u,(A+B*u)%M) for u in range(l,r) if s<=(A+B*u)%M<t]
        assert first_rectangle_witness(M,A,B,l,r,s,t)==(expected[0] if expected else None)
    return dict(all_verified=True,minimum_cases=minima,rectangle_cases=rectangles,
                additional_signed_rectangle_cases=10000,
                maximum_modulus_for_minimum=24,maximum_modulus_for_all_rectangles=8)


def large():
    rng=random.Random(2026120203)
    rows=[]
    for bits in [2**k for k in range(1,13)]:
        M=1<<bits;times=[];details=[]
        for sample in range(16):
            A=rng.randrange(M);B=rng.randrange(M)
            if sample==0:B=0
            if sample==1:B=M-1
            l=rng.randrange(M);r=rng.randrange(l+1,M+1)
            if sample%2:
                u0=rng.randrange(l,r);v0=(A+B*u0)%M
                s=rng.randrange(v0+1);t=rng.randrange(v0+1,M+1)
            else:
                s=rng.randrange(M+1);t=rng.randrange(s,M+1)
            work=MinimumWork();start=time.perf_counter_ns()
            got=first_rectangle_witness(M,A,B,l,r,s,t,work)
            ns=time.perf_counter_ns()-start
            count=rectangle_count(M,A,B,l,r,s,t)
            assert (got is None)==(count==0)
            if got is not None:
                u,v=got
                assert l<=u<r and s<=v<t and v==(A+B*u)%M
                assert rectangle_count(M,A,B,l,u,s,t)==0
                assert rectangle_count(M,A,B,u,u+1,v,v+1)==1
            assert work.modulus_descents<=bits
            times.append(ns)
            details.append(dict(A_hex=hex(A),B_hex=hex(B),left_hex=hex(l),right_hex=hex(r),
                low_hex=hex(s),high_hex=hex(t),count_hex=hex(count),
                witness=None if got is None else [hex(got[0]),hex(got[1])],
                work=asdict(work),elapsed_ns=ns))
        row=dict(modulus_exponent_bits=bits,samples=len(details),all_verified=True,
            witness_median_ns=statistics.median(times),witness_min_ns=min(times),
            witness_max_ns=max(times),max_modulus_descents=max(d['work']['modulus_descents'] for d in details),
            inputs_and_results=details)
        rows.append(row)
        print(json.dumps({k:row[k] for k in ['modulus_exponent_bits','witness_median_ns','max_modulus_descents']}),flush=True)
    return dict(seed=2026120203,total_cases=sum(r['samples'] for r in rows),all_verified=True,rows=rows)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=HERE/'affine-minimum-audit.json')
    args=parser.parse_args()
    start=time.perf_counter();s=small();print(json.dumps(s),flush=True);l=large()
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    out=dict(public_byline='Dom the Developer',python=platform.python_version(),
        machine=platform.machine(),small=s,large=l,
        source_sha256=sha(HERE/'affine_minimum.py'),counter_source_sha256=sha(HERE/'affine_count.py'),
        audit_source_sha256=sha(Path(__file__)),total_elapsed_seconds=time.perf_counter()-start,
        scope='Exact local affine graph witnesses. No factorization target is accepted or recovered. Large checks use the independently implemented floor-sum counter and direct arithmetic.',
        selection_rule='Smallest qualifying u, computed directly by reducing the slope gcd and minimizing displacement in the inverse graph.')
    p=args.output;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'output':str(p),'seconds':out['total_elapsed_seconds'],'all_verified':True}),flush=True)


if __name__=='__main__':main()
