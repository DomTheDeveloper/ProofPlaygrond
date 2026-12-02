"""Separate fixed allocation coverage. By Dom the Developer.

Diagnostic rerun of the previously verified 140 direct counts, not new inputs
or a performance benchmark. No histogram, baseline or structural verifier runs.
"""
from datetime import datetime, timezone
import gc
import hashlib
import importlib.util
import json
from pathlib import Path
import platform
import sys
from time import perf_counter_ns
import tracemalloc

HERE = Path(__file__).resolve().parent
SOURCE = HERE/'cancellation_experiment.py'
RESULTS = HERE/'cancellation-results.json'
SOURCE_HASH = '035af06eef68821114a8d488057282ae04a4126c491373f3e9f7443449bae697'
RESULTS_HASH = '528ec3030febe18002d1cd02c1caff157989665b17b68a3ca8793bf991f02811'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def probe(module, prior):
    n, expected = prior['N'], prior['count']
    gc.collect()
    tracemalloc.start()
    began = perf_counter_ns()
    memo, answer, timing_diagnostics = module.direct_construct(n)
    assert answer == expected
    current, peak = tracemalloc.get_traced_memory()
    elapsed = perf_counter_ns()-began
    tracemalloc.stop()
    counters = memo.counters()
    assert counters == prior['direct']['cold_counters']
    payload = 8*(len(memo.keys)+len(memo.values))
    assert payload == prior['direct']['retained_core_payload_bytes']
    return {'N':n, 'input_bits':n.bit_length(), 'count':answer,
            'status':'matched_previously_verified_scalar_and_counters',
            'peak_traced_python_bytes':peak, 'current_traced_python_bytes':current,
            'elapsed_with_tracing_ns':elapsed,
            'memo_states_including_preseeded_one':len(memo.keys),
            'max_recursion_depth':memo.max_depth,
            'retained_core_payload_bytes':payload,
            'group_visits':memo.group_visits,
            'nonzero_blocks':memo.nonzero_blocks}


def main():
    if len(sys.argv) != 1:
        raise SystemExit('Fixed existing 140-input allocation sweep only; no arguments accepted.')
    began = perf_counter_ns()
    assert digest(SOURCE) == SOURCE_HASH
    assert digest(RESULTS) == RESULTS_HASH
    prior = json.loads(RESULTS.read_text())
    assert prior['status'] == 'passed_with_declared_scope'
    spec = importlib.util.spec_from_file_location('frozen_direct_cancellation',SOURCE)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert [c['N'] for c in prior['cases']] == list(module.MODULI)
    # Expected scalars and the entire old receipt exist before any trace starts.
    cases = [probe(module, row) for row in prior['cases']]
    max_peak = max(c['peak_traced_python_bytes'] for c in cases)
    max_payload = max(c['retained_core_payload_bytes'] for c in cases)
    max_depth = max(c['max_recursion_depth'] for c in cases)
    assert digest(SOURCE) == SOURCE_HASH
    assert digest(RESULTS) == RESULTS_HASH
    elapsed = perf_counter_ns()-began
    result = {
        'title':'Direct-cancellation allocation coverage over the fixed suite',
        'author':'Dom the Developer',
        'created_at_utc':datetime.now(timezone.utc).isoformat(),
        'status':'passed_with_declared_scope',
        'python':platform.python_version(),
        'diagnostic_kind':'Separate direct-only allocation rerun over all previously verified inputs',
        'modulus_count':len(cases), 'maximum_input_bits':24,
        'new_independent_inputs':0,
        'fresh_direct_constructions':len(cases),
        'histogram_reruns':0, 'summatory_baseline_reruns':0,
        'structural_verifier_reruns':0,
        'trace_scope':'Fresh DirectCounter initialization, complete cold direct query/memo construction, returned timing diagnostics and final comparison to the already verified scalar. Method state remains alive at the reading. Expected scalar, prior record, imports, interpreter state and earlier sweep rows predate tracing; no histogram or structural verifier is allocated in a trace. GC is requested before each trace and excluded from the per-trace elapsed time.',
        'comparison_scope':'The scalar comparison occurs inside each trace. Original cold counters and retained payloads are checked after tracing. No independent reference calculation is repeated.',
        'measurement_scope':'One tracemalloc window per fixed input in the original fixed order. Reports Python-traced allocations, not process RSS, native totals, a worst-case bound beyond this suite, or a repeated timing distribution. Allocation behavior depends on the Python process. Traced timings include instrumentation and are not ordinary-speed benchmarks.',
        'maximum_peak_traced_python_bytes':max_peak,
        'inputs_attaining_maximum_peak':[c['N'] for c in cases if c['peak_traced_python_bytes']==max_peak],
        'maximum_retained_core_payload_bytes':max_payload,
        'inputs_attaining_maximum_payload':[c['N'] for c in cases if c['retained_core_payload_bytes']==max_payload],
        'maximum_recursion_depth':max_depth,
        'inputs_attaining_maximum_depth':[c['N'] for c in cases if c['max_recursion_depth']==max_depth],
        'sum_trace_elapsed_ns':sum(c['elapsed_with_tracing_ns'] for c in cases),
        'whole_sweep_before_receipt_assembly_ns':elapsed,
        'timing_boundary':'Whole sweep includes input hash checks, source import, old-receipt loading, per-case garbage collection, tracing, comparisons and final frozen-file checks. Excludes receipt assembly/serialization/write.',
        'preserved_source_sha256':SOURCE_HASH,
        'preserved_results_sha256':RESULTS_HASH,
        'sweep_source_sha256':digest(Path(__file__)),
        'factor_recovery_trials':0, 'cryptographic_size_evaluations':0,
        'cases':cases}
    path = HERE/'memory-sweep.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in (
        'status','modulus_count','maximum_peak_traced_python_bytes',
        'inputs_attaining_maximum_peak','maximum_retained_core_payload_bytes',
        'inputs_attaining_maximum_payload','maximum_recursion_depth',
        'inputs_attaining_maximum_depth','sum_trace_elapsed_ns',
        'whole_sweep_before_receipt_assembly_ns')},indent=2))


if __name__ == '__main__':
    main()
