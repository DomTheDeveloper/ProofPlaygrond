#!/usr/bin/env python3
"""Paired complete-recovery benchmark on the frozen synthetic corpus.

By Dom the Developer. Solvers receive N only. No external target argument.
Standard library only. Existing published measurements are not needed.
"""
from pathlib import Path
import argparse
import ast
import gc
import gzip
import hashlib
import json
import math
import platform
import random
import statistics
import subprocess
import sys
import time
import tracemalloc

import affine_recovery
import box_baselines
import factor_pair
import fermat_reference
from make_wheel import flat_table

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / 'artifacts/reverse-route-speed'
FROZEN_DATASET = 'fcc4c535a21a6e956f8ecbc18077600ccac5e45e7976f69162b3e8291964e312'
METHODS = {
    'boxes_original': lambda N: box_baselines.solve_instrumented(N)[0],
    'boxes_no_counters': box_baselines.solve,
    'affine_rows': affine_recovery.solve,
    'trial_plain': affine_recovery.trial_plain,
    'trial_refined': affine_recovery.trial_refined,
    'fermat_parity': fermat_reference.solve,
    'fermat_wheel128': factor_pair.getPair,
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def percentile(values, fraction):
    return sorted(values)[max(0, math.ceil(len(values) * fraction) - 1)]


def summarize(rows):
    result = {'cases': len(rows), 'methods': {}}
    for name in METHODS:
        medians = [r['median_ns'][name] for r in rows]
        result['methods'][name] = {
            'median_ns': statistics.median(medians),
            'mean_ns': statistics.mean(medians),
            'p95_case_median_ns': percentile(medians, .95),
            'worst_case_median_ns': max(medians),
            'worst_single_call_ns': max(max(r['durations_ns'][name]) for r in rows),
            'sum_case_median_ns': sum(medians),
        }
    for new, old in [('affine_rows', 'boxes_no_counters'),
                     ('fermat_wheel128', 'boxes_no_counters'),
                     ('fermat_wheel128', 'trial_refined'),
                     ('fermat_wheel128', 'fermat_parity')]:
        result.setdefault('paired_speedup_medians', {})[new + '_over_' + old] = statistics.median(
            r['median_ns'][old] / r['median_ns'][new] for r in rows)
    result['work_totals'] = {}
    for method, fields in {
        'boxes': ['count_queries', 'witness_queries', 'exact_product_checks', 'boxes'],
        'affine_rows': ['candidate_rows', 'prefixes_built', 'exact_product_checks',
                        'rectangle_count_queries', 'witness_queries'],
        'trial_plain': ['quotient_checks'], 'trial_refined': ['quotient_checks'],
        'fermat_parity': ['square_tests'], 'fermat_wheel128': ['square_tests', 'exact_product_checks'],
    }.items():
        result['work_totals'][method] = {f: sum(r['work'][method][f] for r in rows) for f in fields}
    return result


def read_hex_payload():
    tree = ast.parse((HERE / 'factor_pair.py').read_text())
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == '_WHEEL_BYTES' for t in node.targets):
            return ast.literal_eval(node.value.args[0])
    raise AssertionError('Missing static wheel bytes')


def setup_and_memory(rows):
    payload = b''.join(a + b for a, b in factor_pair._TABLES)
    builds = []
    for _ in range(9):
        begin = time.perf_counter_ns()
        regenerated = flat_table()
        builds.append(time.perf_counter_ns() - begin)
        assert regenerated == factor_pair._TABLES
    encoded = read_hex_payload()
    loads = []
    for _ in range(9):
        begin = time.perf_counter_ns()
        raw = bytes.fromhex(encoded)
        loaded = tuple((raw[i:i+128], raw[i+128:i+256]) for i in range(0, len(raw), 256))
        loads.append(time.perf_counter_ns() - begin)
        assert loaded == factor_pair._TABLES
    seen = set()
    def deep_size(obj):
        if id(obj) in seen:
            return 0
        seen.add(id(obj))
        return sys.getsizeof(obj) + (sum(deep_size(x) for x in obj) if isinstance(obj, tuple) else 0)
    table_heap = deep_size(factor_pair._TABLES)
    chosen = max((r for r in rows if r['role'] == 'test' and r['product_bits'] == 32),
                 key=lambda r: r['work']['fermat_wheel128']['square_tests'])
    evaluation_memory = {}
    for name, fn in METHODS.items():
        tracemalloc.start()
        answer = fn(chosen['N'])
        current, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        assert answer == tuple(chosen['factors'])
        evaluation_memory[name] = {'peak_traced_bytes': peak, 'retained_traced_bytes': current}
    # Each subprocess starts a fresh interpreter and imports the same files.
    # Record full parent wall time, including interpreter startup and imports.
    cold = {}
    expressions = {
        'boxes_no_counters': ('box_baselines', 'module.solve(N)'),
        'affine_rows': ('affine_recovery', 'module.solve(N)'),
        'fermat_parity': ('fermat_reference', 'module.solve(N)'),
        'fermat_wheel128': ('factor_pair', 'module.getPair(N)'),
    }
    for name, (module_name, expression) in expressions.items():
        durations = []
        script = ('import sys,importlib;sys.path.insert(0,sys.argv[1]);'
                  'N=int(sys.argv[2]);module=importlib.import_module(sys.argv[3]);'
                  'answer=' + expression + ';'
                  'assert answer is not None and answer[0]*answer[1]==N;print(answer)')
        for _ in range(7):
            begin = time.perf_counter_ns()
            subprocess.run([sys.executable, '-B', '-c', script, str(HERE), str(chosen['N']), module_name],
                           check=True, capture_output=True, text=True, timeout=30)
            durations.append(time.perf_counter_ns() - begin)
        cold[name] = {'median_process_wall_ns': statistics.median(durations),
                      'durations_ns': durations}
    return {
        'table_payload_bytes': len(payload), 'table_sha256': hashlib.sha256(payload).hexdigest(),
        'table_python_heap_bytes': table_heap,
        'offline_table_generation_median_ns': statistics.median(builds),
        'offline_table_generation_ns': builds,
        'table_decode_and_tuple_setup_median_ns': statistics.median(loads),
        'table_decode_and_tuple_setup_ns': loads,
        'table_scope': 'All odd target residues modulo 128; no input factors or dataset entries are stored.',
        'memory_case': {k: chosen[k] for k in ('id', 'N', 'factors', 'product_bits')},
        'memory_scope': 'One recorded held-out case with the largest wheel square-test count. Inputs and tables already allocated; evaluation allocations only, not process RSS or an all-input maximum.',
        'evaluation_memory': evaluation_memory,
        'cold_case': {k: chosen[k] for k in ('id', 'N', 'product_bits')},
        'cold_scope': 'Fresh interpreter/import/one complete query, measured by parent wall clock. Filesystem caches are not flushed; disk-cold startup is not claimed.',
        'cold_processes': cold,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=DATA / 'benchmark/recovery-benchmark.json')
    args = parser.parse_args()
    dataset_path = DATA / 'benchmark/dataset.json'
    expected_path = DATA / 'benchmark/expected.json'
    assert sha(dataset_path) == FROZEN_DATASET
    dataset = json.loads(dataset_path.read_text())
    expected_file = json.loads(expected_path.read_text())
    assert expected_file['dataset_sha256'] == FROZEN_DATASET
    expected = {r['id']: (r['p'], r['q']) for r in expected_file['answers']}
    cases = [r for r in dataset['cases'] if r['role'] != 'train']
    training = [r for r in dataset['cases'] if r['role'] == 'train']
    # Training inputs are only validated here; no new parameter is selected.
    for case in training:
        for name, fn in METHODS.items():
            assert fn(case['N']) == expected[case['id']], (name, case['id'])
    random.Random(2026120232).shuffle(cases)
    names = list(METHODS)
    rows = []
    start = time.perf_counter()
    for index, case in enumerate(cases):
        N = case['N']
        wanted = expected[case['id']]
        # Validation and one warm-up call are outside measured calls.
        for name, fn in METHODS.items():
            assert fn(N) == wanted, (name, case['id'])
        durations = {name: [] for name in names}
        for rep in range(7):
            offset = (index + rep) % len(names)
            order = names[offset:] + names[:offset]
            for name in order:
                begin = time.perf_counter_ns()
                answer = METHODS[name](N)
                elapsed = time.perf_counter_ns() - begin
                assert answer == wanted and answer[0] * answer[1] == N
                durations[name].append(elapsed)
        work = {}
        old_answer, work['boxes'] = box_baselines.solve_instrumented(N)
        assert old_answer == wanted
        for name, fn in [('affine_rows', affine_recovery.solve),
                         ('trial_plain', affine_recovery.trial_plain),
                         ('trial_refined', affine_recovery.trial_refined),
                         ('fermat_parity', fermat_reference.solve),
                         ('fermat_wheel128', factor_pair.getPair)]:
            counters = {}
            assert fn(N, counters) == wanted
            work[name] = counters
        row = dict(case, factors=list(answer), durations_ns=durations,
                   median_ns={name: statistics.median(v) for name, v in durations.items()}, work=work)
        rows.append(row)
        if (index + 1) % 500 == 0:
            print(json.dumps({'verified_timed_cases': index + 1, 'elapsed_seconds': round(time.perf_counter() - start, 3)}), flush=True)
    assert len(rows) == 4342 and len(training) == 75
    groups = []
    for n in range(3, 11):
        group = [r for r in rows if r['role'] == 'control' and r['factor_bits'] == n]
        groups.append(dict(role='control', factor_bits=n,
                           product_bits_min=min(r['product_bits'] for r in group),
                           product_bits_max=max(r['product_bits'] for r in group), **summarize(group)))
    for bits in (24, 28, 32):
        group = [r for r in rows if r['role'] == 'test' and r['product_bits'] == bits]
        groups.append(dict(role='test', product_bits=bits, **summarize(group)))
    largest = max(rows, key=lambda r: r['N'])
    setup = setup_and_memory(rows)
    source_paths = ['factor_pair.py', 'fermat_reference.py', 'make_wheel.py',
                    'affine_recovery.py', 'box_baselines.py', 'audit_fast_recovery.py',
                    'original/affine_count.py', 'original/affine_minimum.py',
                    'original/audit_n_only_boxes.py']
    args.output.parent.mkdir(parents=True, exist_ok=True)
    raw_path = args.output.with_name(args.output.stem + '-raw.jsonl.gz')
    raw = ''.join(json.dumps(r, separators=(',', ':')) + '\n' for r in rows).encode()
    raw_path.write_bytes(gzip.compress(raw, mtime=0))
    report = {
        'public_byline': 'Dom the Developer', 'all_verified': True,
        'complete_control_recoveries': 4042, 'held_out_recoveries': 300,
        'training_validation_recoveries': 75, 'total_distinct_recoveries': 4417,
        'timed_distinct_cases': len(rows), 'repetitions': 7,
        'timing_schedule': 'Single complete calls; deterministically shuffled inputs; seven rotations make every solver occupy each position once per input.',
        'timing_scope': 'Warm end-to-end solver calls, including per-N bounds, search, and return verification. Dataset generation, independent answer checking, and diagnostics are outside the measured interval. Static index costs are separate below.',
        'python': sys.version, 'platform': platform.platform(), 'gc_enabled': gc.isenabled(),
        'case_shuffle_seed': 2026120232, 'dataset_sha256': sha(dataset_path),
        'expected_sha256': sha(expected_path),
        'source_sha256': {p: sha(HERE / p) for p in source_paths},
        'source_scope': 'All methods frozen before held-out timings. Wheel size selected using only the 75 training cases. Original box control retains work counters; boxes_no_counters isolates their removal.',
        'groups': groups, 'setup_and_memory': setup,
        'largest_recovered': {k: largest[k] for k in ('id', 'N', 'factors', 'factor_bits', 'product_bits')},
        'raw_file': raw_path.name, 'raw_sha256': sha(raw_path),
        'raw_uncompressed_sha256': hashlib.sha256(raw).hexdigest(),
        'wall_seconds': time.perf_counter() - start,
        'limitations': [
            'Every input is synthetic and below 2^32; all promised factors have equal bit lengths.',
            'The fastest kernel uses classical Fermat search with a fixed residue wheel; it is not a new polynomial graph factorizer.',
            'The affine traversal is a separate optimization and is compared against both old boxes and equally pruned trial division.',
            'The asymptotic search remains exponential; these measurements do not support 1024/2048/4096-bit recovery.',
            'Microbenchmarks are observations from one machine; medians, p95, individual maxima, and raw timings are supplied.',
            'Lean checks arithmetic certificates and scan invariants, not the complete Python loops or performance claims.',
        ],
    }
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'all_verified': True, 'largest_recovered': report['largest_recovered'],
                      'selected_rows': [g for g in groups if g.get('factor_bits') == 10 or g['role'] == 'test'],
                      'receipt': str(args.output), 'wall_seconds': report['wall_seconds']}, indent=2), flush=True)


if __name__ == '__main__':
    main()
