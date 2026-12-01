"""Exact correctness and same-work comparison of the integrated residue solver.

The exact baseline source is bundled and hash-checked; its original commit is provenance.
All test labels remain outside the factor-search functions.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
from math import isqrt,prod
import os
from pathlib import Path
import platform
import random
import resource
import statistics
import sys
from time import perf_counter_ns
import types

HERE=Path(__file__).resolve().parent
RSA=HERE.parents[1]
ROOT=RSA.parents[1]
ATLAS=HERE.parent/'atlas-maps'
sys.path.insert(0,str(ATLAS))
import sum_extraction as new

BASELINE='7ff70c1'
BASELINE_PATH=HERE/'baselines'/'sum_extraction_7ff70c1.py'
BASELINE_SHA256='08fa0bda05e851bddb29beccb7ccec24ec2257506828901d6410ec24a7f6c392'


def baseline():
    raw=BASELINE_PATH.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=BASELINE_SHA256:
        raise ValueError(f'frozen benchmark source hash mismatch: {digest}')
    module=types.ModuleType('frozen_sum_extraction')
    module.__file__=str(BASELINE_PATH)
    exec(compile(raw,str(BASELINE_PATH),'exec'),module.__dict__)
    return module,digest


def retained(index,n,low,high):
    blocks,cells,step,lanes,used=index.layout(n,low,high)
    remainder=index.base.prime_period//prod(p*p for p in used)
    inv=pow(step,-1,remainder)
    prepared=index.prepare((n%remainder)*inv*inv%remainder,omit=used,include_dyadic=False)
    result=[]
    for first,total in lanes:
        origin=(first%remainder)*inv%remainder
        for offset in range(0,total,index.width):
            bits=index.block(prepared,origin+offset,min(index.width,total-offset))
            while bits:
                bit=bits&-bits
                result.append(first+step*(offset+bit.bit_length()-1))
                bits^=bit
    return sorted(result)


def checks():
    counts=Counter()
    rng=random.Random(20261201011)
    for width,cap in ((1,1),(7,16),(31,256),(128,256)):
        shared=new.StreamingIndex(width=width,max_lanes=cap,prefix_min_blocks=0)
        for _ in range(80):
            n=rng.randrange(101,50000)|1
            lo=rng.randrange(0,2000)
            hi=lo+rng.randrange(0,700)
            got=retained(shared,n,lo,hi)
            prepared=shared.base.screen.prepare(n)
            expected=[]
            for a in range(lo,hi+1):
                if shared.base.screen.block(prepared,a,1):
                    expected.append(a)
            assert got==expected,(n,lo,hi,got,expected)
            counts['exact_prefix_windows']+=1
            counts['scalar_positions']+=hi-lo+1
    shared=new.StreamingIndex(width=31,max_lanes=256,prefix_min_blocks=0)
    for _ in range(100):
        n=rng.randrange(101,20000)|1
        lo=rng.randrange(-100,2*isqrt(n)+50)
        hi=lo+rng.randrange(1,500)
        splits=[(d,n//d) for d in range(2,isqrt(n)+1) if n%d==0 and lo<=d+n//d<=hi]
        for blocks,squares,direct in ((0,0,1),(0,5,1),(1,0,8),(1,1,8),(3,4,3),(None,None,1)):
            out=new.extract_sum(n,lo,hi,shared=shared,max_blocks=blocks,max_squares=squares,direct_squares=direct)
            if out['pair']:
                assert tuple(out['pair']) in splits
            else:
                assert not any(sum(pq)<=int(out['covered_sum_through']) for pq in splits)
                if out['status']=='exhausted':assert not splits
            if blocks is not None:assert out['blocks']<=blocks
            if squares is not None:assert out['square_tests']<=squares
            assert out['direct_square_tests']<=out['square_tests']
            if blocks==0 or squares==0:assert out['direct_square_tests']==0
            counts['budget_queries']+=1
    n=1000003*1000033
    lo,hi=new.balanced_sum_interval(n)
    a=new.extract_sum(n,lo,hi,shared=shared,max_blocks=0,max_squares=5)
    assert a['status']=='unknown' and a['blocks']==a['square_tests']==0
    a=new.extract_sum(n,lo,hi,shared=shared,max_blocks=1,max_squares=1)
    assert a['pair']==(1000003,1000033) and a['direct_square_tests']==1 and a['square_tests']==1
    for kwargs in ({'optimize':1},{'prefix_min_blocks':-1},{'prefix_min_blocks':True},
                   {'primes':(3,3)},{'primes':(3,9)},{'width':0},{'max_lanes':0}):
        try:new.StreamingIndex(**kwargs)
        except ValueError:counts['invalid_constructors']+=1
        else:raise AssertionError(kwargs)
    return dict(status='pass',counts=dict(counts))


def heldout_inputs():
    from sympy import nextprime
    rng=random.Random(20261201013)
    rows=[]
    for bits in (32,48,64,72,80,96):
        for geometry,trials in (('balanced',12),('close',8)):
            for trial in range(trials):
                while True:
                    q=int(nextprime(rng.randrange(1<<(bits//2-1),1<<(bits//2))))
                    p=int(nextprime(q if geometry=='close' else rng.randrange(q+1,2*q)))
                    n=p*q
                    if q<p<2*q and n.bit_length()==bits:break
                rows.append(dict(bits=bits,geometry=geometry,trial=trial,N=str(n),p=str(p),q=str(q)))
    return rows


def run(args):
    args.output.mkdir(parents=True,exist_ok=True)
    old,oldhash=baseline()
    corehash=hashlib.sha256((ATLAS/'sum_extraction.py').read_bytes()).hexdigest()
    check=checks()
    (args.output/'optimization-checks.json').write_text(json.dumps(dict(check,core_sha256=corehash),indent=2)+'\n')
    if args.checks_only:
        print(json.dumps(check,indent=2));return
    if hasattr(os,'sched_getaffinity'):
        affinity=os.sched_getaffinity(0)
        os.sched_setaffinity(0,{min(affinity)})
    methods=[('baseline4k',old,old.StreamingIndex()),
             ('optimized4k',new,new.StreamingIndex()),
             ('optimized16k',new,new.StreamingIndex(width=16384))]
    builds=[dict(method=name,build_ns=idx.build_ns,diagnostics_ns=idx.diagnostics_ns,
                 index_serialized_bytes=idx.serialized_bytes,index_python_graph_bytes=idx.python_graph_bytes,
                 width=idx.width) for name,_,idx in methods]
    public=json.loads((RSA/'artifacts/missing-sum-extraction/challenge-windows-expanded.json').read_text())
    source_inputs=json.loads((RSA/'artifacts/missing-sum-extraction/rsa-values.json').read_text())
    challenge_rows=[]
    for rep in range(args.rounds):
        for j,query in enumerate(public['queries']):
            n=int(source_inputs[query['label'].removeprefix('RSA-')][0])
            lo,hi=int(query['half_sum_start']),int(query['half_sum_end'])
            order=methods[(rep+j)%len(methods):]+methods[:(rep+j)%len(methods)]
            for name,mod,idx in order:
                out=mod.extract_sum(n,2*lo,2*hi,shared=idx,max_blocks=None,max_squares=None)
                out.update(method=name,round=rep,label=query['label'],window_index=query['window_index'])
                challenge_rows.append(out)
                if out['pair']:
                    p,q=out['pair'];assert p*q==n and p>1 and q>1
                    print(json.dumps(dict(VERIFIED_CHALLENGE_FACTOR=query['label'],pair=[str(p),str(q)])),flush=True)
                    (args.output/'CHALLENGE_FACTOR.json').write_text(json.dumps(out,indent=2)+'\n')
                    return
                assert out['status']=='exhausted' and int(out['covered_sum_through'])==2*hi
            if (j+1)%28==0:
                print(json.dumps(dict(round=rep,challenge_windows=j+1)),flush=True)
    fresh=heldout_inputs()
    heldout=[]
    for j,row in enumerate(fresh):
        n=int(row['N']);lo,hi=new.balanced_sum_interval(n)
        for name,mod,idx in methods[j%3:]+methods[:j%3]:
            out=mod.extract_sum(n,lo,hi,shared=idx,max_blocks=4096,max_squares=100000)
            out.update(method=name,geometry=row['geometry'],trial=row['trial'],bits=row['bits'])
            if out['pair']:
                assert tuple(out['pair'])==tuple(sorted((int(row['p']),int(row['q']))))
            heldout.append(out)
    summary=[]
    for name,_,_ in methods:
        data=[r for r in challenge_rows if r['method']==name]
        totals=[sum(r['total_ns'] for r in data if r['round']==rep) for rep in range(args.rounds)]
        summary.append(dict(method=name,challenge_queries_per_round=len(public['queries']),
                            median_challenge_total_ns=statistics.median(totals),raw_round_totals_ns=totals,
                            blocks_per_round=sum(r['blocks'] for r in data if r['round']==0),
                            square_tests_per_round=sum(r['square_tests'] for r in data if r['round']==0),
                            projected_positions_per_round=sum(r['projected_positions'] for r in data if r['round']==0),
                            requested_half_sum_positions_per_round=public['summary']['requested_half_sum_positions']))
    freshsummary=[]
    for name,_,_ in methods:
        for bits in (32,48,64,72,80,96):
            for geometry in ('balanced','close'):
                data=[r for r in heldout if r['method']==name and r['bits']==bits and r['geometry']==geometry]
                freshsummary.append(dict(method=name,bits=bits,geometry=geometry,trials=len(data),
                                         factors=sum(bool(r['pair']) for r in data),
                                         statuses=dict(Counter(r['status'] for r in data)),
                                         total_ns=sum(r['total_ns'] for r in data),
                                         median_query_ns=statistics.median(r['total_ns'] for r in data),
                                         square_tests=sum(r['square_tests'] for r in data)))
    assert corehash==hashlib.sha256((ATLAS/'sum_extraction.py').read_bytes()).hexdigest()
    result=dict(baseline_commit=BASELINE,baseline_sha256=oldhash,core_sha256=corehash,
                benchmark_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),checks=check,
                python=sys.version,platform=platform.platform(),affinity=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else None,
                cpu_model=next((l.split(':',1)[1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name')),None),
                peak_process_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                builds=builds,challenge_summary=summary,heldout_summary=freshsummary,
                challenge_rows=challenge_rows,heldout_inputs=fresh,heldout_rows=heldout,
                design='Three rotating policies, same complete224 archived public2^32-half-sum windows. Challenge budgets unbounded solely to compare identical finite work. Heldout120 fresh exact32..96-bit semiprimes use4096-block/100000-square caps;16Kblocks cover4x the maximum projected positions, explicitly not an equal-work budget comparison. Source labels enter only after-return verification. Default4K retains the block width. Diagnostics are included in actual constructor cost. No global factoring conclusion from window exhaustion.')
    (args.output/'optimization-benchmark.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(challenge_summary=summary,heldout_summary=freshsummary,builds=builds),indent=2),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--output',type=Path,default=RSA/'artifacts/missing-sum-extraction/solver-optimization')
    p.add_argument('--rounds',type=int,default=3)
    p.add_argument('--checks-only',action='store_true')
    args=p.parse_args()
    if not 1<=args.rounds<=5:raise ValueError('use1..5 rounds')
    run(args)
