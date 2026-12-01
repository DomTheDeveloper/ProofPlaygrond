"""Run progression-design.json, including paired coverage, costs and independent checks."""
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
import tracemalloc
from collections import Counter
from pathlib import Path
from statistics import median
from time import perf_counter_ns as clock

from bench_power_fibers import DATA, describe_costs, gold, payback, require, sample_rejection
from power_fiber_search import EXTENDED_PRIMES, WIDE_PRIMES, HalfSumIndex, decide, public_bounds, setup
from progression_fibers import ProgressionIndex
from residues import square_table

SPEC = json.loads((DATA/'progression-design.json').read_text())


def build(name):
    square_table.cache_clear()
    start = clock()
    constructor = ProgressionIndex if name.startswith('progressions') else HalfSumIndex
    idx = constructor(EXTENDED_PRIMES if name.endswith('97') else WIDE_PRIMES)
    elapsed = clock()-start
    return idx,elapsed,len(pickle.dumps(idx,protocol=5))


def measure(n,lo,hi,idx,trace=False):
    start=clock()
    bounds=public_bounds(n,lo,hi)
    if isinstance(idx,ProgressionIndex):
        ranked,meta=idx.setup(n,bounds,SPEC['max_blocks'])
    else:
        ranked=setup(n,bounds,idx,SPEC['max_blocks'])
        cells=max(0,bounds[3]-bounds[2]+1)
        meta=dict(layout='contiguous',projected_cells=cells,planned_blocks=(cells+idx.width-1)//idx.width,
                  lanes=1,stride=1)
    after=clock()
    out=decide(n,lo,hi,bounds,ranked,SPEC['max_squares'],trace)
    end=clock()
    if out['pair'] is not None:
        q,p=out['pair']
        require(lo<=q<p<=hi and q*p==n,('published pair',n))
    stop=clock()
    return out,meta,(after-start,end-after,stop-end),ranked,bounds


def compare_record(n,row,out,ranked,bounds,matched):
    if ranked is None:
        return 0
    values=tuple(ranked.candidates(bounds[2],bounds[3],False))
    record=(values,tuple(out['trace']),out['status'],out['square_tests'])
    if n in matched:
        require(matched.pop(n)==record,('progression vs contiguous',n))
        return 1
    if row.startswith('contiguous'):
        matched[n]=record
    return 0


def run(name,rows,bits,writer=None,matched=None):
    gc.collect()
    idx,build_ns,index_bytes=build(name)
    lo,hi=1<<(bits-1),(1<<bits)-1
    cnt=Counter()
    totals=[0,0,0]
    first=None
    digest=hashlib.sha256()
    for n,q,p in rows:
        out,meta,slv,ranked,bounds=measure(n,lo,hi,idx,trace=writer is not None)
        if first is None:
            first=slv
        for i,t in enumerate(slv):
            totals[i]+=t
        if writer is None:
            continue
        path=gold(n,p,lo,hi)
        trace=out['trace']
        for j,(x,v) in enumerate(trace):
            require(path[j][0]==x and (v is None or v==path[j][1]),('decision',n,x,v))
        hit=out['pair'] is not None
        require(not hit or (out['pair']==(q,p) and len(trace)==len(path)),('leaf',n))
        require(out['square_tests']<=SPEC['max_squares'] and out['blocks']<=SPEC['max_blocks'],('cap',n))
        cnt.update(inputs=1,complete=int(hit),certified=out['certified_steps'],attempted=out['attempted_steps'],
                   true_steps=len(path),tests=out['square_tests'],raw_cells=out['half_sum_positions'],
                   projected_cells=meta['projected_cells'],planned_blocks=meta['planned_blocks'],
                   processed_blocks=out['blocks'],zero_test_complete=int(hit and out['square_tests']==0),
                   singleton=int(out['survivors']==1),indexed=int(ranked is not None),**{out['status']:1})
        if ranked is not None:
            cnt['survivors']+=ranked.survivor_count
        cnt['candidate_sets_and_traces_matched']+=compare_record(n,name,out,ranked,bounds,matched)
        row=(bits,name,n,q,p,out['status'],out['half_sum_positions'],meta['projected_cells'],
             meta['lanes'],meta['stride'],meta['planned_blocks'],out['blocks'],out['survivors'],
             out['square_tests'],out['certified_steps'],len(path),*slv)
        writer.writerow(row)
        digest.update(repr((row[:-3],trace)).encode())
    record=describe_costs(totals,first,build_ns,index_bytes,len(rows))
    if writer is not None:
        record.update(counts=dict(cnt),digest=digest.hexdigest())
    return record


def profile_heap(name,cohorts):
    gc.collect()
    square_table.cache_clear()
    tracemalloc.start()
    idx,_,_=build(name)
    gc.collect()
    used,build_peak=tracemalloc.get_traced_memory()
    tracemalloc.reset_peak()
    for bits,rows in cohorts.items():
        lo,hi=1<<(bits-1),(1<<bits)-1
        probes=sorted(rows,key=lambda row: public_bounds(row[0],lo,hi)[3]-public_bounds(row[0],lo,hi)[2])
        for i in range(9):
            measure(probes[(len(probes)-1)*i//8][0],lo,hi,idx)
    current,peak=tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return dict(retained_bytes=used,query_peak_bytes=peak,construction_and_serialization_peak_bytes=build_peak,
                distinct_inputs=9*len(cohorts))


def exact_control(rows):
    # SymPy is a reference implementation only. Its one-time import is reported separately.
    start=clock()
    import sympy
    from sympy.ntheory.factor_ import factor_cache
    imported=clock()-start
    lo,hi=2**31,2**32-1
    results={}
    for name in ('sympy','progressions97_with_sympy'):
        idx,b,size=build('progressions97') if name!='sympy' else (None,0,0)
        totals=[0,0,0]
        first=None
        unassisted=0
        for n,q,p in rows:
            # Each distinct input starts with an empty answer cache in both arms.
            factor_cache.cache_clear()
            if idx is not None:
                out,_,slv,_,_=measure(n,lo,hi,idx)
                s,l,v=slv
                pair=out['pair']
            else:
                pair=None
                s=l=v=0
            if pair is None:
                start=clock()
                pair=tuple(sorted(map(int,sympy.factorint(n))))
                l+=clock()-start
            else:
                unassisted+=1
            start=clock()
            require(len(pair)==2 and lo<=pair[0]<pair[1]<=hi and pair[0]*pair[1]==n,('control',n))
            v+=clock()-start
            require(pair==(q,p),('control label',n))
            if first is None:
                first=(s,l,v)
            for j,t in enumerate((s,l,v)):
                totals[j]+=t
        results[name]=describe_costs(totals,first,b,size,len(rows))
        results[name]['residue_only_hits']=unassisted
    return dict(methods=results,shared_sympy_import_ns=imported,sympy=sympy.__version__,
                estimated_distinct_inputs_for_extra_index=payback(results['progressions97_with_sympy'],results['sympy']),
                note='Both total solvers share the recorded import. Add its time to both cold-start totals. The SymPy factor cache is cleared before every input in both arms, outside the measured query. Ordinary imported code stays warm.')


def main(prior,raw):
    if hasattr(os,'sched_getaffinity'):
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    start=clock()
    with gzip.open(prior,'rt') as file:
        exclude={int(row['N']) for row in csv.DictReader(file)}
    cohorts={bits:sample_rejection(bits,count,SPEC['seeds_by_factor_bits'][str(bits)],exclude)
             for bits,count in SPEC['input_factor_bits_and_counts']}
    generated=clock()-start
    methods=SPEC['policies']
    table={}
    with raw.open('wb') as f, gzip.GzipFile(fileobj=f,mode='wb',mtime=0,filename='') as gz, io.TextIOWrapper(gz,newline='') as stream:
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(('factor_bits','method','N','q_label','p_label','status','raw_cells','projected_cells',
                         'lanes','stride','planned_blocks','processed_blocks','survivors','candidate_square_tests',
                         'certified_steps','true_steps','setup_ns','online_ns','verify_ns'))
        for bits,rows in cohorts.items():
            matched={'47':{},'97':{}}
            table[str(bits)]={m:run(m,rows,bits,writer,matched[m[-2:]]) for m in methods}
    times={s:[] for s in methods}
    for j in range(3):
        for m in methods[j:]+methods[:j]:
            times[m].append(run(m,cohorts[32][:128],32))
    paired={s:{k:median(r[k] for r in rounds) for k in ('build_ns','warm_ns','first_answer_ns','amortized_ns','serialized_index_bytes')}
            for s,rounds in times.items()}
    memory={m:profile_heap(m,cohorts) for m in methods}
    control=exact_control(cohorts[32][:32])
    return dict(design_sha256=hashlib.sha256((DATA/'progression-design.json').read_bytes()).hexdigest(),
                generation_and_exclusions_ns=generated,distinct_prior_excluded=len(exclude),cohorts=table,
                timing_rounds=times,paired_medians=paired,heap_sample=memory,exact_control=control,
                raw_csv_gz_bytes=raw.stat().st_size,elapsed_ns=clock()-start,
                hardware=dict(cpu=next(s.split(':',1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines()
                                       if s.startswith('model name')),python=platform.python_version(),os=platform.platform(),
                              affinity=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else None,
                              peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prior-raw',required=True,type=Path)
    parser.add_argument('--raw',required=True,type=Path)
    args=parser.parse_args()
    print(json.dumps(main(args.prior_raw,args.raw),indent=2))
