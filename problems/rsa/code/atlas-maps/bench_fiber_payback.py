"""Estimate distinct-input payback against a baseline returning a verified answer on every input."""
import csv
import gc
import gzip
import json
import os
import platform
import resource
from time import perf_counter_ns as clock

from bench_power_fibers import DATA, DESIGN, PREVIOUS, build, describe_costs, measured, payback, reference
from bench_progression_fibers import SPEC, build as build_progressions, measure


def rows(path,field,cohort,method_key,method,q):
    out=[]
    with gzip.open(path,'rt') as f:
        for row in csv.DictReader(f):
            if row[field]==cohort and row[method_key]==method:
                out.append(tuple(int(row[k]) for k in ('N','q_label','p_label')))
                if len(out)==q:
                    return out
    raise ValueError('too few source products')


def compare(pairs, bits, names):
    lo,hi=1<<(bits-1),(1<<bits)-1
    import_cost=0
    if bits==32:
        start=clock()
        from sympy import factorint
        from sympy.ntheory.factor_ import factor_cache
        import_cost=clock()-start
    metrics={}
    reference_time={}
    for name in ['unindexed',*names]:
        gc.collect()
        if name=='unindexed':
            idx,b,size=None,0,0
        elif bits==20:
            idx,b,size=build(name)
        else:
            idx,b,size=build_progressions(name)
        setup_once=0
        if name=='empty':
            setup_once,b,size=b,0,0
        first=None
        totals=[0,0,0]
        hits=0
        paired_gain_ns=0
        for n,q,p in pairs:
            if bits==32:
                factor_cache.cache_clear()
            pair=None
            s=l=v=0
            if idx is not None and bits==20:
                out,(s,l,v)=measured(name,n,lo,hi,idx,False)
                pair=out['pair']
            if idx is not None and bits==32:
                out,_,(s,l,v),_,_=measure(n,lo,hi,idx)
                pair=out['pair']
            if idx is not None:
                # The two total algorithms do the same fallback on a miss.
                # Pair its cost per input so process noise cannot create fictitious savings.
                paired_gain_ns += (reference_time[n] if pair is not None else 0) - (s+l+v)
            if pair is None:
                start=clock()
                pair=reference(n,lo,hi,'trial')[0] if bits==20 else tuple(sorted(map(int,factorint(n))))
                fallback=clock()-start
                l+=fallback
                if idx is None:
                    reference_time[n]=fallback
            else:
                hits+=1
            start=clock()
            if len(pair)!=2 or not lo<=pair[0]<pair[1]<=hi or pair[0]*pair[1]!=n:
                raise AssertionError((name,n,pair))
            v+=clock()-start
            if pair!=(q,p):
                raise AssertionError(('source label',n))
            if first is None:
                s+=setup_once
                first=(s,l,v)
            for i,x in enumerate((s,l,v)):
                totals[i]+=x
        metrics[name]=describe_costs(totals,first,b,size,len(pairs))
        metrics[name]['sieve_hits']=hits
        metrics[name]['fallback_calls']=len(pairs)-hits
        gain=(paired_gain_ns-setup_once)/len(pairs)
        metrics[name]['paired_mean_warm_gain_ns']=gain
        metrics[name]['estimated_distinct_inputs_to_repay_vs_unindexed']=max(1,int(b//gain)+1) if gain>0 else None
    for record in metrics.values():
        record['unpaired_timing_crossover_Q']=payback(record,metrics['unindexed'])
    return dict(methods=metrics,shared_dependency_import_ns=import_cost)


if __name__=='__main__':
    if hasattr(os,'sched_getaffinity'):
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    start=clock()
    a=rows(DATA/'contiguous-inputs.csv.gz','cohort','fresh20','policy',PREVIOUS,64)
    b=rows(DATA/'progression-inputs.csv.gz','factor_bits','32','method','contiguous47',32)
    core={'39_40_bits_trial':compare(a,20,[PREVIOUS,*DESIGN['policies']]),
          '63_64_bits_sympy':compare(b,32,SPEC['policies'])}
    core.update(elapsed_ns=clock()-start,python=platform.python_version(),
                peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                note='Exact recovery on every input, product/order/bounds verified. All four 64-bit screen arms and the reference clear SymPy factor_cache before each input. The paired payback estimate cancels the common fallback and final product replay on each input, subtracts all prefilter costs, and charges the extra build to the smallest strictly profitable positive Q. The unpaired crossover is separately reported and can be distorted by timing noise. A null crossover indicates no positive measured warm gain. The two controls share the same host as the main study.')
    print(json.dumps(core,indent=2))
