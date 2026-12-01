"""Deterministic correctness and budget checks for streaming and CRT extraction."""
from math import isqrt
from pathlib import Path
import argparse
import hashlib
import json
import random
import sys
import time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'atlas-maps'))
from sum_extraction import StreamingIndex, balanced_sum_interval, extract_sum, crt_extract


def all_splits(n,low,high):
    return [(d,n//d) for d in range(2,isqrt(n)+1) if n%d==0 and low<=d+n//d<=high]


def run(output=None):
    start=time.perf_counter()
    shared=StreamingIndex(width=64,max_lanes=64)
    counts=dict(odd_input_intervals=0,budget_queries=0,crt_intervals=0,wide_integer_cases=0,
                local_survival_pairs=0,invalid_arguments=0)
    for n in range(5,1500,2):
        low=isqrt(4*n)
        high=n//2+3
        expected=all_splits(n,low,high)
        out=extract_sum(n,low,high,shared=shared,max_blocks=None,max_squares=None)
        assert (out['pair'] is not None)==bool(expected),(n,out,expected)
        if out['pair']:
            assert tuple(out['pair']) in expected
        else:
            assert out['status']=='exhausted'
            assert int(out['covered_sum_through'])==high
        counts['odd_input_intervals']+=1
    rng=random.Random(6081)
    for _ in range(180):
        n=rng.randrange(1501,40000)|1
        low=isqrt(4*n)+rng.randrange(0,50)
        high=low+rng.randrange(1,1500)
        expected=all_splits(n,low,high)
        for blocks,squares in ((0,0),(1,0),(1,1),(2,3),(7,8),(None,None)):
            out=extract_sum(n,low,high,shared=shared,max_blocks=blocks,max_squares=squares)
            if out['pair']:
                assert tuple(out['pair']) in expected,(n,low,high,out,expected)
            else:
                through=int(out['covered_sum_through'])
                assert not [pq for pq in expected if sum(pq)<=through],(n,out,expected)
                if out['status']=='exhausted':
                    assert not expected
            if blocks is not None:
                assert out['blocks']<=blocks
            if squares is not None:
                assert out['square_tests']<=squares
            counts['budget_queries']+=1
    even=extract_sum(12,0,7,shared=shared)
    assert even['status']=='unsupported_even' and even['covered_sum_through']=='-1'
    assert even['half_sum_interval'] is None
    # Force progressive slabs (no warmup), including clipped lower endpoints.
    for p in range(101,180,2):
        for q in range(181,240,2):
            n=p*q
            low=p+q-5
            out=extract_sum(n,low,low+90,shared=shared,max_blocks=None,max_squares=None,warmup_blocks=0)
            assert out['pair'] and out['pair'][0]*out['pair'][1]==n
            counts['local_survival_pairs']+=1
    # Compare exact output counts of both CRT policies in intervals that wrap,
    # cover multiple periods, have arbitrary high offsets, or use tiny bases.
    for base in ((),(3,),(3,5),(3,5,7)):
        for _ in range(30):
            n=rng.randrange(101,30000)|1
            low=rng.randrange(0,5000)
            high=low+rng.randrange(1,5000)
            a=crt_extract(n,low,high,primes=base,mode='join',max_outputs=None,stop_on_factor=False)
            b=crt_extract(n,low,high,primes=base,mode='scan',max_outputs=None,stop_on_factor=False)
            assert a['outputs']==b['outputs'],(n,low,high,base,a,b)
            expected=all_splits(n,low,high)
            assert bool(a['pair'])==bool(expected),(n,a,expected)
            assert bool(b['pair'])==bool(expected),(n,b,expected)
            counts['crt_intervals']+=1
    # No numpy int64 storage: arithmetic remains exact far beyond machine words.
    for bits in (128,512,1024,2048):
        q=(1<<(bits//2))+101
        p=q+204
        n=p*q
        low,high=balanced_sum_interval(n)
        out=extract_sum(n,low,high,shared=shared,max_blocks=8,max_squares=100)
        assert out['pair'] and out['pair'][0]*out['pair'][1]==n,out
        counts['wide_integer_cases']+=1
    for call in (
        lambda: extract_sum(2,1,3,shared=shared),
        lambda: extract_sum(9,8,4,shared=shared),
        lambda: extract_sum(9,1,9,shared=shared,max_blocks=-1),
        lambda: extract_sum(9,1,9,shared=shared,max_squares=-1),
        lambda: crt_extract(91,10,30,primes=(3,9)),
        lambda: crt_extract(91,10,30,primes=(3,3)),
    ):
        try:
            call()
        except ValueError:
            counts['invalid_arguments']+=1
        else:
            raise AssertionError('invalid argument accepted')
    source=Path(__file__).resolve().parents[1]/'atlas-maps'/'sum_extraction.py'
    report=dict(status='pass',counts=counts,elapsed_seconds=time.perf_counter()-start,
                extraction_sha256=hashlib.sha256(source.read_bytes()).hexdigest())
    if output:
        Path(output).parent.mkdir(parents=True,exist_ok=True)
        Path(output).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
    return report

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output')
    run(parser.parse_args().output)
