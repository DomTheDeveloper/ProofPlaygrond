"""Compare the previous and current complete profile and 6,720-position wheel implementations."""
import argparse
from hashlib import sha256
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter_ns as clock
import gc
import json
import os
import subprocess
import sys
import tracemalloc

from check_residues import RSA, WHEEL_PATH, module
from geniustree import primes_through
from math import isqrt

# Separate interpreters load the appropriate helper modules and retain private caches.
PROFILE = """
import sys, time, json, hashlib, tracemalloc
traced = sys.argv[1] == 'heap'
if traced: tracemalloc.start()
t = time.perf_counter_ns()
from geniustree import solve
loaded = time.perf_counter_ns()
resident = tracemalloc.get_traced_memory()[0] if traced else None
costs = []
hashes = []
for line in sys.stdin:
    n = int(line)
    a = time.perf_counter_ns()
    out = solve(n, sieve_index_limit=0, minus3_blocks=0)
    b = time.perf_counter_ns()
    for field in ('sum_gap_residues', 'sum_window', 'power_sum_congruences', 'tooth_search',
                  'factorization', 'sum_search', 'status', 'factors', 'catalog_included',
                  'residue_recovery'):
        out.pop(field, None)
    for field in ('sum_gap_residues', 'sum_window', 'affine_sets', 'power_sum_congruences',
                  'tooth_search', 'factorization', 'residue_recovery'):
        out['costs'].pop(field, None)
    hashes.append(hashlib.sha256(json.dumps(out,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    c = time.perf_counter_ns()
    costs.append((b-a,c-b))
    del out
peak = tracemalloc.get_traced_memory()[1] if traced else None
print(json.dumps(dict(import_ns=loaded-t, online_verify_ns=costs, hashes=hashes, resident=resident, peak=peak)))
"""


def profile_run(root, inputs, traced):
    data = subprocess.check_output([sys.executable,'-c',PROFILE,'heap' if traced else 'time'],
                                   cwd=root/'code'/'atlas-maps',input=''.join(f'{n}\n' for n in inputs),text=True)
    d = json.loads(data)
    hashes = d.pop('hashes')
    pairs = d.pop('online_verify_ns')
    d['mean_online_ns'] = sum(a for a,_ in pairs)/len(pairs)
    d['mean_external_hash_check_ns'] = sum(b for _,b in pairs)/len(pairs)
    d['first_total_ns'] = d['import_ns'] + sum(pairs[0])
    d['amortized_ns'] = d['import_ns']/len(pairs)+d['mean_online_ns']+d['mean_external_hash_check_ns']
    return d,hashes


def reset_wheel(mod):
    if hasattr(mod,'_wheel_column'):
        mod._wheel_column.cache_clear()
        mod._wheel_row.cache_clear()
        mod._LOCAL_SQUARES = {}
        mod._REPEATS = {}
    else:
        mod._sum_residues.cache_clear()
        mod._SQUARES = frozenset()


def rebuild_wheel(mod):
    m = mod._SUM_MOD
    if hasattr(mod,'_wheel_column'):
        mod._LOCAL_SQUARES = {e:frozenset(x*x%e for x in range(e//2+1)) for e in mod._LOCAL_MODULI}
        mod._REPEATS = {e:((1 << m)-1)//((1 << e)-1) for e in mod._LOCAL_MODULI}
    else:
        mod._SQUARES = frozenset(x*x % m for x in range(m))


def wheel_run(mod,rows,reference,traced):
    reset_wheel(mod)
    gc.collect()
    if traced:
        tracemalloc.start()
    t = clock()
    rebuild_wheel(mod)
    build = clock()-t
    resident = tracemalloc.get_traced_memory()[0] if traced else None
    phases,first = [0,0,0],None
    for i,(n,start) in enumerate(rows):
        t = clock()
        oracle = mod._RowOracle(n,16)
        a = clock()
        d = oracle._probe_low_rows(start,start+100000,n)
        b = clock()
        actual = (d,oracle.remaining,oracle.a_min,oracle.witness)
        if actual != reference[i]:
            raise AssertionError((n,start,actual,reference[i]))
        c = clock()
        times = (a-t,b-a,c-b)
        if first is None:
            first = times
        for j,v in enumerate(times):
            phases[j] += v
    peak = tracemalloc.get_traced_memory()[1] if traced else None
    if traced:
        tracemalloc.stop()
    distinct = len({n for n,_ in rows})
    return dict(build_ns=build,mean_probe_SLV_ns=[v/len(rows) for v in phases],
                first_probe_with_build_ns=build+sum(first),
                first_distinct_input_ns=build+(sum(phases) if distinct==1 else sum(first)),
                amortized_per_distinct_input_ns=(build+sum(phases))/distinct,
                warm_ns=sum(phases)/len(rows),build_heap_bytes=resident,peak_traced_bytes=peak,
                distinct_inputs=distinct,probes=len(rows))


def run(previous_rsa):
    from bench_residues import sequence
    pool = list(primes_through(10000))[500:]
    inputs = sequence(pool,1024,6109401)
    samples = [n for n,_,_ in inputs[:48]]
    profiles,expected = {},None
    for name,root in [('published_previous',previous_rsa),('new',RSA)]:
        rr = []
        for j in range(4):
            r,h = profile_run(root,samples,j==3)
            if expected is None:
                expected = h
            if h != expected:
                raise AssertionError('whole profile changed')
            rr.append(r)
        profiles[name] = dict(runs=rr[:3],heap_run=rr[-1],distinct_inputs=len(samples))
    rng = Random(6109402)
    fresh,seen = [],set()
    for n,_,_ in inputs:
        if n%6720 in seen:
            continue
        fresh.append((n,isqrt(n)+rng.randrange(1,14000)))
        seen.add(n%6720)
        if len(fresh) == 256:
            break
    n = samples[0]
    repeated = [(n,isqrt(n)+rng.randrange(1,14000)) for _ in range(256)]
    old = module(previous_rsa/WHEEL_PATH,'old_wheel')
    new = module(RSA/WHEEL_PATH,'new_wheel')
    cold_only = module(RSA/WHEEL_PATH,'cold_only_wheel')
    cold_only._ORDER_AFTER = sys.maxsize
    wheels = {}
    for workload,rows in [('distinct_row_keys',fresh),('same_n_many_offsets',repeated)]:
        reference = []
        for n,start in rows:
            oracle = old._RowOracle(n,16)
            d = oracle._probe_low_rows(start,start+100000,n)
            reference.append((d,oracle.remaining,oracle.a_min,oracle.witness))
        rr = {'previous':[],'packed_only':[],'adaptive':[]}
        for j in range(4):
            order = [('previous',old),('packed_only',cold_only),('adaptive',new)]
            for name,mod in order[j%3:]+order[:j%3]:
                rr[name].append(wheel_run(mod,rows,reference,j==3))
        wheels[workload] = {name:{'runs':lst[:3],'heap_run':lst[-1],'median_warm_ns':median(r['warm_ns'] for r in lst[:3])}
                            for name,lst in rr.items()}
    return dict(wheel=wheels,profiles=profiles,seeds=[6109401,6109402],promote_on_visit=new._ORDER_AFTER,
                profile_output_check=sha256(''.join(expected).encode()).hexdigest(),
                previous_solver_sha256=sha256((previous_rsa/'code/atlas-maps/geniustree.py').read_bytes()).hexdigest(),
                previous_wheel_sha256=sha256((previous_rsa/WHEEL_PATH).read_bytes()).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('previous_rsa',type=Path,help='problems/rsa from the baseline commit')
    args = parser.parse_args()
    if hasattr(os,'sched_getaffinity'):
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    t = clock()
    results = run(args.previous_rsa.resolve())
    results['elapsed_ns'] = clock()-t
    print(json.dumps(results,indent=2))
