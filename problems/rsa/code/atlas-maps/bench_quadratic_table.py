"""Publish the minimal-period table and compare routes returning the identical three integers."""
import argparse
import csv
import gc
import hashlib
import json
import os
import platform
import resource
import struct
import tracemalloc
from array import array
from math import gcd
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter_ns as clock

from power_congruences import degree_plan, power_charts, power_measurement, quadratic_residues


def generic(n):
    record=power_measurement(n,2)
    m,value=record['max_unit_modulus'],record['power_sum_residue']
    return m,(value+2*n) % m,(value-2*n) % m


def full_map():
    return [quadratic_residues(r+1440) for r in range(1440)]


def one_coordinate():
    return array('H',(quadratic_residues(r+1440)[1] for r in range(1440) if r%6 in (1,5)))


def build(name):
    if name=='full':
        tab=full_map()
        return lambda n:tab[n%1440],tab
    if name=='packed':
        data=one_coordinate()
        return lambda n:quadratic_residues(n,data),data
    if name=='generic':
        degree_plan(2)
        return generic,None
    return quadratic_residues,None


def main(directory):
    started=clock()
    if hasattr(os,'sched_getaffinity'):
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    rows=full_map()
    compact=one_coordinate()
    table=directory/'quadratic-residues.csv'
    with table.open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('N_mod_1440','max_unit_modulus','sum_squared','gap_squared'))
        w.writerows((r,*row) for r,row in enumerate(rows) if gcd(r,6)==1)
    little=bytes().join(struct.pack('<H',v) for v in compact)
    (directory/'quadratic-sum-u16le.bin').write_bytes(little)
    count=0
    for n in range(2,11522):
        expected=generic(n)
        assert quadratic_residues(n)==quadratic_residues(n,compact)==rows[n%1440]==expected
        profile=power_charts(n)
        assert profile['powers']=={str(k):power_measurement(n,k) for k in (1,2)}
        s=profile['squared_factor_coordinates']
        assert (s['modulus'],s['sum_squared'],s['gap_squared'])==expected
        count+=1
    def published(r):
        return rows[r%1440] if gcd(r,6)==1 else None
    for d in (720,480,288):
        assert any(published(r)!=published(r+d) for r in range(1440))
    rng=Random(1230031)
    methods=('generic','formula','full','packed')
    stats={}
    for bits in (40,512,2048):
        # Cost-only workload of distinct public integers, independent of factor labels.
        samples=[]
        seen=set()
        while len(samples)<1024:
            n=rng.getrandbits(bits)|(1<<(bits-1))|1
            if gcd(n,6)==1 and n not in seen:
                samples.append(n)
                seen.add(n)
        check=[quadratic_residues(n) for n in samples]
        per={name:[] for name in methods}
        for rep in range(7):
            for name in methods[rep%4:]+methods[:rep%4]:
                degree_plan.cache_clear()
                start=clock()
                f,tab=build(name)
                built=clock()
                # The formula has neither a shared plan nor an allocated index.
                b=built-start if name!='formula' else 0
                online=verify=0
                first=None
                for n,ex in zip(samples,check):
                    t=clock()
                    ans=f(n)
                    u=clock()
                    if ans!=ex:
                        raise AssertionError((name,n,ans,ex))
                    v=clock()
                    online+=u-t
                    verify+=v-u
                    if first is None:
                        first=b+v-t
                per[name].append(dict(B_ns=b,S_ns=0,L_ns=online/len(samples),V_ns=verify/len(samples),
                                      first_ns=first,amortized_ns=(b+online+verify)/len(samples)))
        med={s:{k:median(x[k] for x in rounds) for k in rounds[0]} for s,rounds in per.items()}
        def threshold(name):
            x=med[name]; y=med['formula']
            gain=y['L_ns']+y['V_ns']-x['L_ns']-x['V_ns']
            return max(1,int((x['B_ns']-y['B_ns'])//gain)+1) if gain>0 else None
        stats[bits]=dict(Q=len(samples),medians=med,rounds=per,
                         estimated_Q_vs_formula={s:threshold(s) for s in methods if s!='formula'})
    heap={}
    for s in methods:
        gc.collect();degree_plan.cache_clear()
        tracemalloc.start()
        f,tab=build(s)
        resident,buildpeak=tracemalloc.get_traced_memory()
        tracemalloc.reset_peak()
        for n in samples:
            f(n)
        live,peak=tracemalloc.get_traced_memory()
        tracemalloc.stop()
        heap[s]=dict(retained_bytes=resident,build_peak_bytes=buildpeak,query_peak_bytes=peak)
    return dict(exhaustive_inputs=count,period=1440,eligible_classes=len(compact),table_bytes=table.stat().st_size,
                packed_bytes=len(little),packed_sha256=hashlib.sha256(little).hexdigest(),
                stats=stats,heap=heap,elapsed_ns=clock()-started,python=platform.python_version(),
                cpu=next(s.split(':',1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')),
                peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                verification='Timed component V compares with a precomputed independent-of-query public reference; its construction is charged to the validation harness only. A returned public congruence needs no online teacher labels.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    args=parser.parse_args()
    print(json.dumps(main(args.directory),indent=2))
