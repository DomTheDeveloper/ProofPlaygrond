#!/usr/bin/env python3
"""Fixed synthetic larger-product feature experiment. By Dom the Developer.

Generate known factors, predict a small structural feature from N alone, then
validate using labels. No factoring search or third-party target is used.
"""
from collections import Counter
import gc
from hashlib import sha256
import importlib.metadata
import json
from math import gcd
from pathlib import Path
import platform
import secrets
from statistics import median
import sys
from time import get_clock_info, perf_counter_ns
from cryptography.hazmat.backends.openssl.backend import backend
from cryptography.hazmat.primitives.asymmetric import rsa
from sympy import isprime
from feature import predict_feature
from verify_recorded import FIXED_GROUPS, check_case, require, summarize

ROOT = Path(__file__).resolve().parent
RSA_ROOT = ROOT.parents[3]
RESULT_DIR = RSA_ROOT / 'artifacts' / 'algebraic-sequences' / 'round17' / 'experiment'
BATCHES = 9
TARGET_CALLS_PER_BATCH = 100_000


def generate_small_operand(bits, counters):
    while True:
        candidate = secrets.randbits(bits) | (1 << (bits - 1)) | 1
        counters['random_odd_candidates'] += 1
        if isprime(candidate):
            return candidate


def generate_group(B, count):
    rows, counters = [], Counter()
    started = perf_counter_ns()
    while len(rows) < count:
        if B >= 1024:
            numbers = rsa.generate_private_key(public_exponent=65537, key_size=B).private_numbers()
            p, q = sorted((numbers.p, numbers.q), reverse=True)
            N = numbers.public_numbers.n
            require(p * q == N and gcd(65537, (p - 1) * (q - 1)) == 1,
                    'Synthetic RSA key generation invariant failed.')
            del numbers
            counters['backend_key_generations'] += 1
        else:
            b = B // 2
            p, q = generate_small_operand(b, counters), generate_small_operand(b, counters)
            p, q = max(p, q), min(p, q)
            N = p * q
        if p == q or p.bit_length() != B // 2 or q.bit_length() != B // 2 or N.bit_length() != B:
            counters['rejected_pairs'] += 1
            continue
        rows.append({'N': N, 'p': p, 'q': q})
    return rows, perf_counter_ns() - started, dict(counters)


def measure_feature(inputs):
    cycles = max(1, TARGET_CALLS_PER_BATCH // len(inputs))
    for _ in range(20):
        for N in inputs:
            predict_feature(N)
    times, enabled = [], gc.isenabled()
    if enabled:
        gc.disable()
    try:
        for _ in range(BATCHES):
            started = perf_counter_ns()
            for _ in range(cycles):
                for N in inputs:
                    last = predict_feature(N)
            times.append(perf_counter_ns() - started)
    finally:
        if enabled:
            gc.enable()
    require(last == predict_feature(inputs[-1]), 'Timed result changed.')
    calls = cycles * len(inputs)
    per_call = [elapsed / calls for elapsed in times]
    return {'batches': BATCHES, 'cycles_per_batch': cycles, 'cases_per_cycle': len(inputs),
            'calls_per_batch': calls, 'batch_elapsed_ns': times,
            'median_ns_per_call': median(per_call), 'min_ns_per_call': min(per_call),
            'max_ns_per_call': max(per_call), 'warmup_calls': 20 * len(inputs),
            'gc_disabled_during_batches': True,
            'scope': 'Stored Python int inputs; includes low3, join class, conditional mod16/mod32 features, guards, dictionary creation, dispatch and loop overhead. Excludes generation, parsing, validation, graph construction and factor recovery.'}


def main():
    require(len(sys.argv) == 1, 'This fixed experiment accepts no arguments.')
    groups, generated = [], []
    for B, count in FIXED_GROUPS:
        cases, elapsed, counters = generate_group(B, count)
        generated.extend(cases)
        method = ('cryptography RSA key generation using OpenSSL, public exponent 65537'
                  if B >= 1024 else 'Independent uniformly sampled odd b-bit candidates accepted by SymPy isprime; reject pairs without exact product width')
        status = ('Standard cryptographic key generation; no separate primality certificate exported'
                  if B >= 1024 else ('SymPy definitive primality test below 2^64'
                                     if B // 2 <= 64 else 'SymPy strong BPSW probable-prime acceptance; no primality certificate'))
        groups.append({'product_bits': B, 'operand_bits': B // 2,
                       'generation': {'method': method, 'primality_status': status,
                                      'elapsed_ns': elapsed, 'counters': counters}})
        print(json.dumps({'phase': 'generated', 'product_bits': B, 'cases': count,
                          'seconds': elapsed / 1e9}), flush=True)
    inputs = [case['N'] for case in generated]
    require(len(inputs) == 205 and len(set(inputs)) == 205, 'Unexpected input count or duplicate.')
    started = perf_counter_ns()
    predictions = [predict_feature(N) for N in inputs]
    prediction_once_ns = perf_counter_ns() - started
    # All N-only predictions exist before the first ground-truth validation.
    rows = []
    for group in groups:
        B = group['product_bits']
        selected = [(case, prediction) for case, prediction in zip(generated, predictions)
                    if case['N'].bit_length() == B]
        started, group_rows = perf_counter_ns(), []
        for case, prediction in selected:
            N, p, q = case['N'], case['p'], case['q']
            truth = check_case(N, p, q, prediction)
            group_rows.append({'N_hex': hex(N), 'p_hex': hex(p), 'q_hex': hex(q),
                               'prediction': prediction, 'ground_truth': truth,
                               'all_claimed_features_correct': True})
        group['validation_elapsed_ns'] = perf_counter_ns() - started
        group['counts'] = summarize(group_rows)
        group['feature_measurement'] = measure_feature([case['N'] for case, _ in selected])
        rows.extend(group_rows)
        print(json.dumps({'phase': 'validated_and_measured', 'product_bits': B,
                          'counts': group['counts'],
                          'median_ns_per_call': group['feature_measurement']['median_ns_per_call']}), flush=True)
    clock = get_clock_info('perf_counter')
    result = {'byline': 'Dom the Developer', 'passed': True,
              'scope': 'Fixed larger synthetic-product low-XOR/join-feature checks. No factors are recovered from N.',
              'conditional_domain': 'Distinct odd operands of equal bit width; this experiment also requires exactly twice that product width.',
              'fixed_groups': [{'product_bits': B, 'count': count} for B, count in FIXED_GROUPS],
              'counts': summarize(rows), 'groups': groups, 'rows': rows,
              'predictor_input_fields': ['N'],
              'all_predictions_completed_before_ground_truth_validation': True,
              'factor_recovery_performed': False, 'third_party_inputs_used': False,
              'synthetic_labels_published_for_verification_only': True,
              'private_key_material_recorded': 'Only p,q,N for newly generated synthetic fixtures; no real keys or private exponent recorded. Fixtures must never be used for security.',
              'primality_scope': 'The feature theorem requires oddness, not primality. Generation methods and certification limits are reported per group.',
              'sample_model_scope': 'Finite samples and the exact-product-width restriction do not establish uniform residue probabilities or a factorization speed.',
              'prediction_once_for_all_cases_ns': prediction_once_ns,
              'generation_total_ns': sum(g['generation']['elapsed_ns'] for g in groups),
              'validation_total_ns': sum(g['validation_elapsed_ns'] for g in groups),
              'measurement_scope': 'Diagnostic warm stored-integer Python latency, including interpreter and allocation overhead. No input-reading or asymptotic scaling claim; no factorization timing.',
              'environment': {'python': sys.version, 'implementation': platform.python_implementation(),
                              'platform': platform.platform(), 'machine': platform.machine(),
                              'sympy': importlib.metadata.version('sympy'),
                              'cryptography': importlib.metadata.version('cryptography'),
                              'openssl': backend.openssl_version_text(),
                              'timer': {'implementation': clock.implementation, 'resolution_seconds': clock.resolution,
                                        'monotonic': clock.monotonic, 'adjustable': clock.adjustable}},
              'source_sha256': {name: sha256((ROOT / name).read_bytes()).hexdigest()
                                for name in ('feature.py', 'run_experiment.py', 'verify_recorded.py')}}
    RESULT_DIR.mkdir(parents=True, exist_ok=True)
    (RESULT_DIR / 'results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'phase': 'complete', 'passed': True, 'counts': result['counts'],
                      'generation_seconds': result['generation_total_ns'] / 1e9,
                      'validation_seconds': result['validation_total_ns'] / 1e9}, indent=2), flush=True)


if __name__ == '__main__':
    main()
