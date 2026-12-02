#!/usr/bin/env python3
"""Bounded exhaustive and large-width invariant checks of affine counting.

Public byline: Dom the Developer.
The large cases are affine modular graphs, not factor-recovery instances.
"""
import argparse
from dataclasses import asdict
import hashlib
import json
from math import gcd
from pathlib import Path
import platform
import random
import statistics
import time

from affine_count import Work, floor_sum, rectangle_count, first_witness

HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def small_audit():
    floor_cases = rectangles = witnesses = 0
    for m in range(1, 17):
        for n in range(17):
            for a in range(-m, m + 1):
                for b in range(-m, m + 1):
                    assert floor_sum(n, m, a, b) == sum((a*i+b)//m for i in range(n))
                    floor_cases += 1
    # Every modulus, canonical coefficient, and rectangle through M=8.
    # Includes all even/nonunit and zero slopes, not only permutations.
    for M in range(1, 9):
        intervals = [(l,r) for l in range(M+1) for r in range(l,M+1)]
        for A in range(M):
            for B in range(M):
                graph = [(A+B*u) % M for u in range(M)]
                for l,r in intervals:
                    for s,t in intervals:
                        expected = [(u,graph[u]) for u in range(l,r) if s <= graph[u] < t]
                        work = Work()
                        count = rectangle_count(M,A,B,l,r,s,t,work)
                        assert count == len(expected)
                        # A conservative Euclidean bound per two floor sums.
                        assert work.euclidean_rounds <= 4*M.bit_length()+4
                        rectangles += 1
                        got = first_witness(M,A,B,l,r,s,t)
                        assert got == (expected[0] if expected else None)
                        witnesses += 1
    # Noncanonical signed coordinates and coefficients are a separate audit.
    rng = random.Random(2026120201)
    signed_cases = 0
    for _ in range(10000):
        M=rng.randrange(1,65); A=rng.randrange(-1000,1001);B=rng.randrange(-1000,1001)
        l=rng.randrange(-100,101);r=l+rng.randrange(101)
        s=rng.randrange(M+1);t=rng.randrange(s,M+1)
        expected=[(u,(A+B*u)%M) for u in range(l,r) if s <= (A+B*u)%M < t]
        assert rectangle_count(M,A,B,l,r,s,t)==len(expected)
        assert first_witness(M,A,B,l,r,s,t)==(expected[0] if expected else None)
        signed_cases += 1
    return dict(all_verified=True, floor_sum_cases=floor_cases,
                exhaustive_moduli=list(range(1,9)),
                exhaustive_rectangle_cases=rectangles,
                exhaustive_first_witness_cases=witnesses,
                additional_signed_cases=signed_cases)


def large_audit():
    rng = random.Random(2026120202)
    rows=[]
    for bits in [2**k for k in range(1,13)]:
        M=1<<bits
        timings=[]; details=[]; max_rounds=0
        for sample in range(8):
            A=rng.randrange(M);B=rng.randrange(M)|1
            l=rng.randrange(M);r=rng.randrange(l+1,M+1)
            planted=rng.randrange(l,r);v=(A+B*planted)%M
            s=rng.randrange(v+1);t=rng.randrange(v+1,M+1)
            work=Work();start=time.perf_counter_ns()
            c=rectangle_count(M,A,B,l,r,s,t,work)
            elapsed=time.perf_counter_ns()-start
            assert c>0
            assert 0 <= c <= min(r-l,t-s)
            # Full row is a permutation; column count is known exactly.
            assert gcd(B,M)==1
            assert rectangle_count(M,A,B,0,M,s,t)==t-s
            # Independently supplied inverse graph gives the same rectangle.
            inv=pow(B,-1,M)
            assert c==rectangle_count(M,(-inv*A)%M,inv,s,t,l,r)
            um=(l+r)//2;vm=(s+t)//2
            assert c==rectangle_count(M,A,B,l,um,s,t)+rectangle_count(M,A,B,um,r,s,t)
            assert c==rectangle_count(M,A,B,l,r,s,vm)+rectangle_count(M,A,B,l,r,vm,t)
            assert c+rectangle_count(M,A,B,l,r,0,s)+rectangle_count(M,A,B,l,r,t,M)==r-l
            assert rectangle_count(M,A,B,planted,planted+1,s,t)==1
            assert c==rectangle_count(M,A+3*M,B-5*M,l,r,s,t)
            assert work.euclidean_rounds<=4*bits+8
            timings.append(elapsed);max_rounds=max(max_rounds,work.euclidean_rounds)
            row=dict(A_hex=hex(A),B_hex=hex(B),left_hex=hex(l),right_hex=hex(r),
                     low_hex=hex(s),high_hex=hex(t),planted_u_hex=hex(planted),
                     count_hex=hex(c),count_work=asdict(work))
            # One general large witness per width keeps this a bounded audit.
            if sample==0:
                ww=Work();start=time.perf_counter_ns()
                witness=first_witness(M,A,B,l,r,s,t,ww)
                witness_ns=time.perf_counter_ns()-start
                assert witness is not None
                u,value=witness
                assert l<=u<r and s<=value<t and value==(A+B*u)%M
                assert rectangle_count(M,A,B,l,u,s,t)==0
                assert rectangle_count(M,A,B,u,u+1,s,t)==1
                assert ww.bisection_steps <= (r-l-1).bit_length()
                row.update(witness_u_hex=hex(u),witness_v_hex=hex(value),
                           witness_work=asdict(ww),witness_ns=witness_ns,
                           witness_leastness_checked=True)
            details.append(row)
        rows.append(dict(modulus_exponent_bits=bits,modulus='2^bits',
            samples=8,all_verified=True,count_median_ns=statistics.median(timings),
            count_min_ns=min(timings),count_max_ns=max(timings),
            max_count_euclidean_rounds=max_rounds,inputs_and_results=details))
        print(json.dumps({'bits':bits,'count_median_us':statistics.median(timings)/1000,
            'max_rounds':max_rounds,'witness_ms':details[0]['witness_ns']/1e6}),flush=True)
    return dict(seed=2026120202,total_cases=sum(x['samples'] for x in rows),
                all_verified=True,rows=rows)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=HERE/'affine-count-audit.json')
    parser.add_argument('--large-only',action='store_true')
    args=parser.parse_args();start=time.perf_counter()
    small=None if args.large_only else small_audit()
    if small:print(json.dumps(small),flush=True)
    large=large_audit()
    receipt=dict(public_byline='Dom the Developer',python=platform.python_version(),
        machine=platform.machine(),source_sha256=sha(HERE/'affine_count.py'),
        audit_source_sha256=sha(Path(__file__)),
        experiment='Exact affine modular rectangle counting and first-witness extraction',
        small=small,large=large,total_elapsed_seconds=time.perf_counter()-start,
        scope=[
            'The input is an affine modular graph and a rectangle, not a factorization target.',
            'No range of length proportional to the large modulus is enumerated.',
            'Large cases verify algebraic invariants; exhaustive checks occur only in the declared small domains.',
            'Count time is measured separately from the additional invariant checks.',
            'Witness extraction uses exact count-guided bisection; it does not identify an ordinary factor.',
            'O(log M) Euclidean iterations are arithmetic iterations, not unit-cost bit operations.'])
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'output':str(args.output),'elapsed_seconds':receipt['total_elapsed_seconds'],'all_verified':True}),flush=True)


if __name__=='__main__':
    main()
