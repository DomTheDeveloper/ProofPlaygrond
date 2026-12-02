"""Frozen full-call algebra benchmark, by Dom the Developer.

Run only after the coordinator releases the timing window. This runner reads
public algebra inputs and audit results; it performs no factor search.
"""
from __future__ import annotations
import gc
import hashlib
import json
from math import gcd
from pathlib import Path
import platform
import statistics
import sys
import time

from rectangular_product import (
    RectangleCounts, OperationCounts, GeometricCounts, PochhammerCounts,
    rectangular_value, streamed_rectangular_value, independent_rowwise_value,
)

H = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    if sys.argv[1:] != ['--run']:
        raise SystemExit('After timing release: python rectangular_benchmark.py --run')
    destination = H/'rectangular_benchmark_results.json'
    if destination.exists():
        raise RuntimeError('The frozen benchmark has already been recorded.')
    manifest = json.loads((H/'rectangular_freeze.json').read_text())
    for relative, expected_hash in manifest['source_sha256'].items():
        assert sha(H.parent/relative) == expected_hash, relative
    plan = json.loads((H/'rectangular_benchmark_plan.json').read_text())
    audit = json.loads((H/'rectangular_audit_results.json').read_text())
    assert audit['all_passed'] and not audit['timings_collected']
    assert plan['repetitions']==3 and plan['warmups_per_method_per_case']==1
    assert plan['methods']==['rectangular_value','independent_rowwise_value','streamed_rectangular_value']
    functions = {'rectangular_value':rectangular_value,
                 'independent_rowwise_value':independent_rowwise_value,
                 'streamed_rectangular_value':streamed_rectangular_value}
    expected = {(row['A'],row['B']):row['result'] for row in audit['large_cases']}
    n,c,u,v = (plan[key] for key in ('modulus','c','u','v'))
    rows = []
    was_enabled = gc.isenabled()
    gc.disable()
    try:
        for A,B in plan['rectangles']:
            args = (n,c,u,v,A,B)
            for function in functions.values():
                assert function(*args)==expected[(A,B)]
            arrays = {name:[] for name in functions}
            paired = []
            row_paired = []
            for repetition in range(3):
                order = list(functions)
                order = order[repetition:]+order[:repetition]
                pair = {}
                for name in order:
                    start = time.perf_counter_ns()
                    value = functions[name](*args)
                    elapsed = time.perf_counter_ns()-start
                    assert value==expected[(A,B)]
                    arrays[name].append(elapsed)
                    pair[name] = elapsed
                paired.append(pair['streamed_rectangular_value']/pair['rectangular_value'])
                row_paired.append(pair['independent_rowwise_value']/pair['rectangular_value'])
            medians = {name:statistics.median(values) for name,values in arrays.items()}
            rows.append({'A':A,'B':B,'factors':A*B,'result':expected[(A,B)],
                         'times_ns':arrays,'median_ns':medians,
                         'streaming_over_rectangular':medians['streamed_rectangular_value']/medians['rectangular_value'],
                         'rowwise_over_rectangular':medians['independent_rowwise_value']/medians['rectangular_value'],
                         'paired_speedups':paired,'median_paired_speedup':statistics.median(paired),
                         'rowwise_paired_speedups':row_paired,'median_rowwise_paired_speedup':statistics.median(row_paired)})
    finally:
        if was_enabled: gc.enable()

    # Count calls only after every timing measurement has finished.
    for row in rows:
        rc,kc,geoc = RectangleCounts(),OperationCounts(),GeometricCounts()
        value = rectangular_value(n,c,u,v,row['A'],row['B'],stats=rc,
                                  kernel_stats=kc,geometric_stats=geoc)
        assert value==row['result'] and gcd(value,n)==1
        assert geoc.trailing_zero_coefficients_removed==0
        assert geoc.constant_polynomial_shortcuts==geoc.zero_polynomial_shortcuts==0
        row.update({'rectangle_counts':rc.to_dict(),'kernel_counts':kc.to_dict(),
                    'geometric_counts':geoc.to_dict(),
                    'streamed_modular_products':2*row['factors']-1})
        rr,rk,rg,rp = RectangleCounts(),OperationCounts(),GeometricCounts(),PochhammerCounts()
        value = independent_rowwise_value(n,c,u,v,row['A'],row['B'],stats=rr,
                                          kernel_stats=rk,geometric_stats=rg,
                                          pochhammer_stats=rp)
        assert value==row['result']
        assert rg.trailing_zero_coefficients_removed==0
        row['independent_rowwise_counts'] = {
            'rectangle_counts':rr.to_dict(),'kernel_counts':rk.to_dict(),
            'geometric_counts':rg.to_dict(),'pochhammer_counts':rp.to_dict()}
    report = {'author':'Dom the Developer','scope':plan['scope'],'plan':plan,
              'python':sys.version,'platform':platform.platform(),
              'timed_gc_enabled':False,'all_results_match':True,
              'freeze_sha256':sha(H/'rectangular_freeze.json'),
              'source_sha256':manifest['source_sha256'],'rows':rows}
    destination.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'all_results_match':True,'rows':[
        {'A':r['A'],'B':r['B'],
         'rectangular_ms':r['median_ns']['rectangular_value']/1e6,
         'rowwise_ms':r['median_ns']['independent_rowwise_value']/1e6,
         'streamed_ms':r['median_ns']['streamed_rectangular_value']/1e6,
         'streaming_speedup':r['streaming_over_rectangular'],
         'rowwise_speedup':r['rowwise_over_rectangular']} for r in rows]}))


if __name__=='__main__':
    main()
