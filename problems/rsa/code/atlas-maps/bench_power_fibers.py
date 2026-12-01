"""Evaluate the fixed design.json. Only the scorer and data generator receive factor labels."""
import argparse
import csv
import gc
import gzip
import hashlib
import io
import json
import os
import pickle
import platform
import resource
import struct
import tracemalloc
from collections import Counter
from math import floor, isqrt
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter_ns as clock

from bench_residues import direction, guard, prepare_guard, sequence
from geniustree import primes_through
from power_fiber_search import decide, HalfSumIndex, public_bounds, setup
from residues import SumWindowIndex, square_table

DATA = Path(__file__).resolve().parents[2]/'artifacts'/'power-sum-fibers'
DESIGN = json.loads((DATA/'design.json').read_text())
PREVIOUS = 'previous_endpoints'


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def sample_rejection(bits,count,seed,exclude=()):
    rng = Random(seed)
    low,high = 1 << (bits-1),(1 << bits)-1
    trial = primes_through(isqrt(high))
    def draw():
        while True:
            x = rng.randrange(low|1,high+1,2)
            for d in trial:
                if d*d > x:
                    return x
                if x%d == 0:
                    break
            else:
                return x
    rows,seen = [],set(exclude)
    while len(rows)<count:
        q,p = sorted((draw(),draw()))
        n = q*p
        if q < p and n not in seen:
            seen.add(n)
            rows.append((n,q,p))
    return rows


def build(name):
    square_table.cache_clear()
    start = clock()
    if name == PREVIOUS:
        idx = SumWindowIndex(256)
        representation = (idx.width,idx.tables)
    else:
        idx = HalfSumIndex(**DESIGN['policies'][name],width=DESIGN['word_block_positions'])
        representation = (idx.width,idx.plain,idx.sparse)
    elapsed = clock()-start
    return idx,elapsed,len(pickle.dumps(representation,protocol=5))


def old_query(n,low,high,idx,prep,trace):
    g = guard('tiled windows',idx,n,prep)
    x0,x1 = isqrt(n)+1,min(high,n//low)
    tested = g[-1]
    out = dict(status='factor',pair=None,square_tests=tested,certified_steps=0,attempted_steps=0,
               half_sum_positions=(prep[1]-prep[0])//2+1,blocks=None,survivors=None)
    if trace:
        out['trace']=[]
    while x0<x1:
        x=(x0+x1)//2
        y=direction(n,x,g[0],g[1])
        out['attempted_steps']+=1
        if trace:
            out['trace'].append((x,y))
        if y is None:
            out['status']='unresolved_bracket'
            return out
        out['certified_steps']+=1
        if y:
            x0=x+1
        else:
            x1=x
    out['pair']=(n//x0,x0)
    return out


def measured(name,n,low,high,idx,trace):
    start = clock()
    if name == PREVIOUS:
        prep = prepare_guard('tiled windows',idx,n,low,high)
        after = clock()
        out = old_query(n,low,high,idx,prep,trace)
    else:
        bound = public_bounds(n,low,high)
        rs = setup(n,bound,idx,DESIGN['max_blocks'])
        after = clock()
        out = decide(n,low,high,bound,rs,DESIGN['max_candidate_square_tests'],trace)
    end = clock()
    if out['pair'] is not None:
        q,p=out['pair']
        require(low<=q<p<=high and q*p==n,('public verification',n))
    verified = clock()
    return out,(after-start,end-after,verified-end)


def gold(n,p,low,high):
    a,b = isqrt(n)+1,min(high,n//low)
    path=[]
    while a<b:
        x=(a+b)//2
        path.append((x,p>x))
        if p>x:
            a=x+1
        else:
            b=x
    return path


def describe_costs(totals,first,b,size,q):
    return dict(build_ns=b,first_SLV_ns=list(first),mean_SLV_ns=[x/q for x in totals],
                first_answer_ns=b+sum(first),warm_ns=sum(totals)/q,
                amortized_ns=(b+sum(totals))/q,serialized_index_bytes=size,distinct_inputs=q)


def run(name,rows,low,high,writer=None,cohort=None):
    gc.collect()
    idx,b,size = build(name)
    empty_setup = b if name=='empty' else 0
    b -= empty_setup
    digest = hashlib.sha256()
    counts = Counter()
    totals,first = [0,0,0],None
    audit_start=clock()
    for i,(n,q,p) in enumerate(rows):
        out,slv = measured(name,n,low,high,idx,trace=writer is not None)
        if i==0:
            first=(slv[0]+empty_setup,slv[1],slv[2])
            slv=first
        for j,v in enumerate(slv):
            totals[j]+=v
        if writer is None:
            continue
        path = gold(n,p,low,high)
        trace = out['trace']
        for j,(x,d) in enumerate(trace):
            require(x==path[j][0] and (d is None or d==path[j][1]),('direction',name,n,x,d))
        hit = out['pair'] is not None
        require(not hit or (out['pair']==(q,p) and len(trace)==len(path)),('leaf',name,n))
        require(out['square_tests']<=16,('budget',name,n))
        counts.update(inputs=1,complete_teeth=int(hit),true_path_steps=len(path),
                      certified_steps=out['certified_steps'],attempted_steps=out['attempted_steps'],
                      square_tests=out['square_tests'],half_sum_positions=out['half_sum_positions'],
                      **{out['status']:1})
        if out['survivors'] is not None:
            counts.update(indexed_inputs=1,survivors=out['survivors'],blocks=out['blocks'],
                          singleton_inputs=int(out['survivors']==1))
        row=[cohort,name,n,q,p,out['status'],out['half_sum_positions'],out['blocks'],out['survivors'],
             out['square_tests'],out['certified_steps'],len(path)]
        writer.writerow(row)
        digest.update(repr((row[2:],trace)).encode())
    result=describe_costs(totals,first,b,size,len(rows))
    result['elapsed_loop_including_scorer_ns']=clock()-audit_start
    if writer is not None:
        result.update(counts=dict(counts),path_digest=digest.hexdigest())
    return result


def memory(name,cohorts):
    gc.collect()
    square_table.cache_clear()
    tracemalloc.start()
    idx,_,_ = build(name)
    gc.collect()
    resident = tracemalloc.get_traced_memory()[0]
    tracemalloc.reset_peak()
    for bits,rows in cohorts:
        lo,hi=1<<(bits-1),(1<<bits)-1
        for n,_,_ in rows:
            measured(name,n,lo,hi,idx,False)
    current,peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return dict(retained_index_traced_bytes=resident,query_peak_traced_bytes=peak,
                after_queries_traced_bytes=current,number_of_inputs=sum(len(x[1]) for x in cohorts))


def reference(n,lo,hi,method):
    if method=='trial':
        q=max(lo,(n+hi-1)//hi)|1
        limit=isqrt(n)
        tried=0
        while q<=limit:
            tried+=1
            if n%q==0:
                return (q,n//q),tried
            q+=2
    elif method=='fermat':
        _,_,start,stop=public_bounds(n,lo,hi)
        for j,a in enumerate(range(start,stop+1),1):
            delta=a*a-n
            d=isqrt(delta)
            if d*d==delta and lo<=a-d<a+d<=hi:
                return (a-d,a+d),j
    raise AssertionError(('reference domain',n,method))


def exact(rows,bits):
    lo,hi=1<<(bits-1),(1<<bits)-1
    result={}
    for name in ('trial','fermat','wide_lift_with_trial'):
        if name=='wide_lift_with_trial':
            idx,b,size=build('wide_lift')
        else:
            b=size=0
        totals,first,tries,misses=[0,0,0],None,0,0
        for n,q,p in rows:
            start=clock()
            if name=='wide_lift_with_trial':
                bb=public_bounds(n,lo,hi)
                rs=setup(n,bb,idx,DESIGN['max_blocks'])
                after=clock()
                ans=decide(n,lo,hi,bb,rs,16)
                pair=ans['pair']
                if pair is None:
                    pair,work=reference(n,lo,hi,'trial')
                    misses+=1
                    tries+=work
            else:
                after=start
                pair,work=reference(n,lo,hi,name)
                tries+=work
            done=clock()
            a,big=pair
            require(lo<=a<big<=hi and a*big==n,('reference verify',name,n))
            end=clock()
            require(pair==(q,p),('reference label',n))
            times=(after-start,done-after,end-done)
            if first is None:
                first=times
            for j,v in enumerate(times):
                totals[j]+=v
        result[name]=describe_costs(totals,first,b,size,len(rows))
        result[name].update(fallbacks=misses,reference_trial_or_square_tests=tries)
    return result


def payback(new,old):
    gain=old['warm_ns']-new['warm_ns']
    return max(1,floor((new['build_ns']-old['build_ns'])/gain)+1) if gain>0 else None


def main(raw):
    if hasattr(os,'sched_getaffinity'):
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    started=clock()
    samples={}
    for spec in DESIGN['cohorts']:
        name,bits,q,seed=(spec[k] for k in ('id','factor_bits','inputs','seed'))
        if name=='historical20':
            pool=[p for p in primes_through((1<<bits)-1) if p>=1<<(bits-1)]
            rows=sequence(pool,q,seed)
        else:
            excluded={n for n,_,_ in samples['historical20'][1]} if name=='fresh20' else ()
            rows=sample_rejection(bits,q,seed,excluded)
        samples[name]=(bits,rows)
    generation=clock()-started
    policies=[PREVIOUS,*DESIGN['policies']]
    measurements={}
    with raw.open('wb') as output, gzip.GzipFile(fileobj=output,mode='wb',mtime=0,filename='') as zipped:
        with io.TextIOWrapper(zipped,encoding='utf8',newline='') as stream:
            writer=csv.writer(stream,lineterminator='\n')
            writer.writerow(('cohort','policy','N','q_label','p_label','status','half_sum_positions',
                             'indexed_blocks','survivors','candidate_square_tests','certified_steps','true_steps'))
            for name,(bits,rows) in samples.items():
                methods=policies if bits<=24 else [PREVIOUS,'empty','seven','wide_prime','wide_lift']
                data={s:run(s,rows,1<<(bits-1),(1<<bits)-1,writer,name) for s in methods}
                if 'seven_dense' in data:
                    require(data['seven_dense']['path_digest']==data['seven_lift']['path_digest'],('dense versus sparse',name))
                measurements[name]=data
    times={name:[] for name in policies}
    for j in range(3):
        for name in policies[j:]+policies[:j]:
            times[name].append(run(name,samples['fresh20'][1][:256],2**19,2**20-1))
    summary={s:{k:median(r[k] for r in rounds) for k in ('build_ns','first_answer_ns','warm_ns','amortized_ns')}
             for s,rounds in times.items()}
    # Memory sample includes the largest affordable public span per cohort.
    memrows=[]
    for bits,rows in samples.values():
        limit=DESIGN['word_block_positions']*DESIGN['max_blocks']
        lo,hi=1<<(bits-1),(1<<bits)-1
        selected=list(rows[:12])
        best=None
        for row in rows:
            _,_,a,b=public_bounds(row[0],lo,hi)
            if b-a+1<=limit and (best is None or b-a+1>best[0]):
                best=(b-a+1,row)
        if best and best[1] not in selected:
            selected.append(best[1])
        memrows.append((bits,selected))
    heaps={name:memory(name,memrows) for name in policies}
    exact_baselines={name:exact(samples[name][1][:n],samples[name][0]) for name,n in [('fresh20',64),('fresh24',32)]}
    paybacks={k:payback(summary[k],summary['empty']) for k in policies}
    return {'generation_ns':generation,'design_sha256':hashlib.sha256((DATA/'design.json').read_bytes()).hexdigest(),
            'raw_csv_gz_bytes':raw.stat().st_size,'cohorts':measurements,'timing_rounds':times,'paired_medians':summary,
            'heap_sample':heaps,'payback_Q_dense_to_sparse_same_output':payback(summary['seven_lift'],summary['seven_dense']),
            'payback_Q_dense_vs_sparse_same_output':payback(summary['seven_dense'],summary['seven_lift']),
            'attempt_payback_Q_vs_empty_different_coverage':paybacks,'exact_baselines':exact_baselines,
            'exact_estimated_payback_Q_vs_trial':{name:payback(x['wide_lift_with_trial'],x['trial']) for name,x in exact_baselines.items()},
            'elapsed_ns':clock()-started,'hardware':{'cpu':next(s.split(':',1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')),
            'python':platform.python_version(),'os':platform.platform(),'clock':'perf_counter_ns','word_bits':8*struct.calcsize('P'),
            'affinity':sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else None,
            'peak_RSS_KiB':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--raw',type=Path,required=True,help='output path for per-input compressed CSV')
    args=parser.parse_args()
    print(json.dumps(main(args.raw),indent=2))
