"""Independent arithmetic oracles and finite collision-stage measurements.

No covering family of HH rows is constructed. Collision examples have declared
rows/windows and known answers. The guard benchmark measures a product modulo
one specified integer, not factoring throughput. Timings exclude tracemalloc;
peak allocations are obtained in separate passes.
"""

import argparse
import json
from math import gcd, prod
import os
from pathlib import Path
import platform
import random
import sys
from time import perf_counter
import tracemalloc

import hh_collision as hc
from hh_sieve import build_index, prepare


def trim(poly):
    result = list(poly) or [0]
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result


def naive_mul(a, b, modulus):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] = (result[i + j] + x * y) % modulus
    return trim(result)


def naive_remainder(a, divisor, modulus):
    result = trim(a)
    while len(result) >= len(divisor) and result != [0]:
        shift, leading = len(result) - len(divisor), result[-1]
        for j, coefficient in enumerate(divisor):
            result[shift + j] = (result[shift + j] - leading * coefficient) % modulus
        result = trim(result)
    return result


def naive_inverse(f, count, modulus):
    result = [1]
    for k in range(1, count):
        result.append(-sum(f[i] * result[k - i] for i in range(1, min(k, len(f) - 1) + 1)) % modulus)
    return result


def horner(poly, x, modulus):
    value = 0
    for coefficient in reversed(poly):
        value = (value * x + coefficient) % modulus
    return value


def polynomial_checks():
    rng = random.Random(2026120101)
    counts = dict(multiplications=0, monic_remainders=0, series_inverses=0,
                  evaluation_lists=0, evaluated_points=0, product_trees=0)
    moduli = (2, 4, 6, 8, 9, 15, 21, 25, 35, 49, 77, 101, 255, 256, 257, 65535, 65536, 65537)
    for modulus in moduli:
        for length in (1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33):
            for dense in (False, True):
                a = [modulus - 1] * length if dense else [rng.randrange(modulus) for _ in range(length)]
                b = [modulus - 1] * (length + 1) if dense else [rng.randrange(modulus) for _ in range(length + 1)]
                assert hc._mul(a, b, modulus) == naive_mul(a, b, modulus)
                counts['multiplications'] += 1
            f = [1] + [rng.randrange(modulus) for _ in range(max(0, length - 1))]
            assert hc._inverse_series(f, length, modulus) == naive_inverse(f, length, modulus)
            counts['series_inverses'] += 1
        for _ in range(36):
            poly = [rng.randrange(modulus) for _ in range(rng.randrange(1, 66))]
            divisor = [rng.randrange(modulus) for _ in range(rng.randrange(0, 34))] + [1]
            assert hc._remainder(poly, divisor, modulus) == naive_remainder(poly, divisor, modulus)
            counts['monic_remainders'] += 1
            points = [rng.randrange(modulus) for _ in range(rng.randrange(0, 34))]
            if points:
                points[-1] = points[0]  # Repeated points are intentional.
            evaluated = hc._evaluate(poly, points, modulus)
            assert evaluated == [horner(poly, x, modulus) for x in points]
            counts['evaluation_lists'] += 1
            counts['evaluated_points'] += len(points)
            tree = hc._product_tree(points, modulus)
            expected = [1]
            for x in points:
                expected = naive_mul(expected, [-x % modulus, 1], modulus)
            assert (tree[-1][0] if tree else [1]) == expected
            counts['product_trees'] += 1
        assert hc._mul([0], [0, 1], modulus) == [0]
        assert hc._evaluate([0], [0, 0, 1], modulus) == [0, 0, 0]
    return {'moduli': moduli, **counts}


def linear_product(N, alpha, H):
    value = product_value = 1
    for _ in range(H):
        value = value * alpha % N
        product_value = product_value * (value - 1) % N
    return product_value


def guard_checks():
    cases, statuses = 0, {}
    for N in (2, 3, 4, 6, 7, 8, 9, 15, 21, 25, 35, 49, 55, 77, 91, 143):
        for alpha in (-2, -1, 0, 1, 2, 3, 5, 7, 10):
            for H in (0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 15, 16, 17, 31):
                result = hc.order_guard(N, alpha, H)
                statuses[result['status']] = statuses.get(result['status'], 0) + 1
                ga = gcd(alpha, N)
                if ga != 1:
                    assert result['factor'] == ga
                    assert result['status'] == ('factor' if ga < N else 'nonunit')
                else:
                    expected = linear_product(N, alpha, H)
                    assert result['product_mod_N'] == expected
                    assert result['gcd'] == gcd(expected, N)
                    if result['status'] == 'certified':
                        assert gcd(expected, N) == 1
                    elif result['status'] == 'factor':
                        assert 1 < result['factor'] < N and N % result['factor'] == 0
                        assert result['verified']
                    else:
                        assert result['status'] == 'small_order'
                        assert 1 <= result['period'] <= H
                        assert pow(alpha, result['period'], N) == 1
                cases += 1
    for args in ((1, 2, 3), (77, 2, -1)):
        try:
            hc.order_guard(*args)
        except ValueError:
            pass
        else:
            raise AssertionError('invalid guard arguments were accepted')
    return {'cases': cases, 'statuses': statuses}


def merge_intervals(intervals):
    result = []
    for lo, hi in sorted(intervals):
        if lo == hi:
            continue
        if result and lo <= result[-1][1]:
            result[-1] = (result[-1][0], max(result[-1][1], hi))
        else:
            result.append((lo, hi))
    return result


def accepted_index_checks():
    rng = random.Random(2026120102)
    cases, branches = 0, {'CRT': 0, 'direct': 0, 'zero': 0}
    for _ in range(600):
        primes = (3, 5, 7, 11)[:rng.randrange(5)]
        masks = tuple((ell, bytes(rng.randrange(2) for _ in range(ell))) for ell in primes)
        intervals = []
        for _ in range(rng.randrange(1, 5)):
            lo = rng.randrange(-150, 151)
            intervals.append((lo, lo + rng.randrange(0, 100)))
        intervals = merge_intervals(intervals)
        W = sum(hi - lo for lo, hi in intervals)
        period, survivors = prod(primes), prod(sum(mask) for _, mask in masks)
        actual = list(hc._accepted_indices(masks, intervals, period, survivors, W))
        expected = [k for lo, hi in intervals for k in range(lo, hi)
                    if all(mask[k % ell] for ell, mask in masks)]
        assert actual == expected
        branches['zero' if not survivors else 'direct' if survivors > W else 'CRT'] += 1
        cases += 1
    return {'cases': cases, 'branches': branches}


def memory_pass(function, *args, **kwargs):
    tracemalloc.start()
    start = perf_counter()
    result = function(*args, **kwargs)
    seconds = perf_counter() - start
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return result, peak, seconds


def crt_pair(a, m, b, n):
    return (a + m * ((b - a) * pow(m, -1, n) % n)) % (m * n)


def collision_checks():
    cache, shared = {}, {}

    def index_for(primes, N):
        if primes not in cache:
            start = perf_counter()
            cache[primes] = build_index(primes)
            shared[str(primes)] = {'primes': primes, 'build_seconds': perf_counter() - start,
                                  'square_flag_payload_bytes': cache[primes].payload_bytes, 'inputs': set()}
        shared[str(primes)]['inputs'].add(N)
        return cache[primes]

    fixtures = [
        ('aligned_two_row_batch_gcd', 100160063, ((1, 2, 3, 1), (2, 1, 3, 1)), (5, 7), 2, 3300, 3400, True, 'factor', 'batch_gcd', (10007, 10009)),
        ('single_row_batch_gcd', 47897, ((1, 8, 1, 0),), (5, 7), 2, 1900, 1930, 'auto', 'factor', 'batch_gcd', (211, 227)),
        ('global_match', 77, ((1, 1, 1, 0),), (3, 5), 2, 18, 20, 'auto', 'factor', 'global_match', (7, 11)),
        ('spurious_global_match', 77, ((1, 1, 1, 0),), (3, 5), 2, 48, 49, 'auto', 'exhausted', None, None),
        ('guard_factor', 77, ((1, 1, 1, 0),), (3, 5), 2, 0, 10, 'auto', 'factor', None, (7, 11)),
        ('small_order', 77, ((1, 1, 1, 0),), (3, 5), 1, 0, 3, 'auto', 'small_order', None, None),
        ('nonunit', 77, ((1, 1, 1, 0),), (3, 5), 0, 0, 3, 'auto', 'nonunit', None, None),
        ('input_gcd_factor', 77, ((1, 1, 1, 0),), (3, 5), 7, 0, 3, 'auto', 'factor', None, (7, 11)),
        ('negative_window_weights', 77, ((-1, -1, 1, 0),), (3, 5), 2, -18, -16, True, 'factor', 'global_match', (7, 11)),
        ('opposite_sign_weights', 77, ((1, -1, 1, 0),), (3, 5), 2, 4, 5, True, 'factor', 'batch_gcd', (7, 11)),
        ('degenerate_fresh_primes', 77, ((5, 7, 1, 0),), (5, 7), 2, 104, 105, True, 'factor', 'batch_gcd', (7, 11)),
        ('repeated_factor', 49, ((1, 1, 1, 0),), (3, 5), 3, 14, 15, 'auto', 'factor', 'batch_gcd', (7, 7)),
        ('prime_input_exhausted', 101, ((1, 1, 1, 0),), (3, 5), 2, 0, 5, 'auto', 'exhausted', None, None),
        ('empty_window', 77, ((1, 1, 1, 0),), (3, 5), 2, 4, 4, 'auto', 'exhausted', None, None),
    ]
    reports = []
    for name, N, parameters, primes, beta, lo, hi, align, status, via, factor_pair in fixtures:
        index = index_for(primes, N)
        start = perf_counter()
        rows = tuple(prepare(N, *row, index=index) for row in parameters)
        row_setup_seconds = perf_counter() - start
        start = perf_counter()
        result = hc.collide(rows, beta, lo, hi, align=align)
        wall_seconds = perf_counter() - start
        assert result['status'] == status, (name, result)
        assert result['factor_pair'] == factor_pair, (name, result)
        if via is not None:
            assert result['via'] == via, (name, result)
        if name == 'aligned_two_row_batch_gcd':
            assert result['metrics']['groups'] == 1
        if name == 'spurious_global_match':
            assert result['metrics']['global_matches'] == 1
        replay, peak, memory_seconds = memory_pass(hc.collide, rows, beta, lo, hi, align=align)
        assert replay['status'] == status and replay['factor_pair'] == factor_pair
        ledger = hc.cost_record(rows, result, build_seconds=shared[str(primes)]['build_seconds'], peak_bytes=peak)
        reports.append({'name': name, 'N': N, 'rows': parameters, 'primes': primes, 'beta': beta,
                        'window': [lo, hi], 'alignment': align, 'result': result,
                        'external_row_setup_seconds': row_setup_seconds,
                        'wall_seconds_without_tracing': wall_seconds,
                        'separate_memory_pass_seconds': memory_seconds, 'cost': ledger})
    # The huge phase envelope is charged by the proxy; auto must choose raw.
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    index = index_for(primes, 47897)
    L = prod(ell for ell in primes if ell != 7)
    rows = []
    for tau in (0, 1, 2):
        b0 = tau * pow(2, -1, 7) % 7
        a0 = (tau - b0) * pow(47897, -1, 49) % 49
        a, b = crt_pair(a0, 49, 1, L), crt_pair(b0, 49, 1, L)
        rows.append(prepare(47897, a, b, 7, 1, index))
    raw = hc._candidate_plan(rows, -4, 5, False)
    aligned = hc._candidate_plan(rows, -4, 5, True)
    assert aligned[1] > 10**9 and raw[1] == 8
    start = perf_counter()
    fallback = hc.collide(rows, 2, -4, 5)
    fallback_seconds = perf_counter() - start
    assert fallback['metrics']['aligned'] is False
    assert fallback['metrics']['guard_H'] == 8
    assert fallback['metrics']['planned_union_positions'] <= 27
    shared_records = []
    for record in shared.values():
        inputs = sorted(record.pop('inputs'))
        record['Q_distinct_inputs'] = len(inputs)
        record['input_values'] = inputs
        record['amortized_build_seconds'] = record['build_seconds'] / len(inputs)
        shared_records.append(record)
    return {'cases': reports, 'huge_CRT_auto_fallback': {'raw_H': raw[1], 'aligned_H': aligned[1],
            'raw_proxy': raw[2], 'aligned_proxy': aligned[2], 'result': fallback,
            'wall_seconds_without_tracing': fallback_seconds}, 'shared_indices': shared_records}


def guard_benchmarks():
    N, alpha = 1000000007, 5
    reports = []
    assert not tracemalloc.is_tracing()
    for H in (1024, 16384, 262144, 1048576):
        start = perf_counter()
        blocked = hc.order_guard(N, alpha, H)
        blocked_seconds = perf_counter() - start
        start = perf_counter()
        expected = linear_product(N, alpha, H)
        linear_seconds = perf_counter() - start
        assert blocked['product_mod_N'] == expected
        assert blocked['status'] == 'certified' and gcd(expected, N) == 1
        replay, blocked_peak, blocked_memory_seconds = memory_pass(hc.order_guard, N, alpha, H)
        repeated, linear_peak, linear_memory_seconds = memory_pass(linear_product, N, alpha, H)
        assert replay['product_mod_N'] == expected == repeated
        reports.append({
            'N': N, 'alpha': alpha, 'H': H, 'product_mod_N': expected,
            'blocked_result': blocked, 'blocked_seconds': blocked_seconds,
            'linear_seconds': linear_seconds, 'linear_over_blocked_time_ratio': linear_seconds / blocked_seconds,
            'blocked_python_traced_peak_bytes': blocked_peak, 'linear_python_traced_peak_bytes': linear_peak,
            'separate_memory_pass_seconds': {'blocked': blocked_memory_seconds, 'linear': linear_memory_seconds},
            'cost': {
                'model': 'classical bit arithmetic; M_int(s) denotes s-bit integer multiplication; no unit-cost big integers',
                'parameters': {'N_bits': N.bit_length(), 'H': H, 'B': blocked['block_size'], 'Q_distinct_inputs': 1},
                'T_build': {'seconds': 0.0, 'bound': 'no reusable index'},
                'T_setup': {'seconds': None, 'included_in': 'T_online', 'bound': 'block polynomial and evaluation-point setup included in total guard call'},
                'T_online': {'seconds': blocked_seconds, 'includes_setup': True,
                             'bound': 'O(P(ceil(sqrt(H)),b)*log(2+H)^2 + sqrt(H)*b^3), with P as in hh_collision.cost_record'},
                'T_verify': {'seconds': linear_seconds, 'bound': 'O(H*M_int(b)) independent linear product oracle'},
                'S_index': {'bytes': 0, 'bound': 'no retained index'},
                'S_peak': {'python_traced_peak_bytes': blocked_peak,
                           'bound': 'O(sqrt(H)*(b+log(H+2))*log(H+2)) bits for product/remainder trees, conservatively'},
            },
        })
    return reports


def run():
    start = perf_counter()
    polynomials = polynomial_checks()
    polynomial_seconds = perf_counter() - start
    start = perf_counter()
    guards = guard_checks()
    guard_seconds = perf_counter() - start
    start = perf_counter()
    indices = accepted_index_checks()
    index_seconds = perf_counter() - start
    collisions = collision_checks()
    benchmarks = guard_benchmarks()
    cpu_file = Path('/proc/cpuinfo')
    cpu = next((line.split(':', 1)[1].strip() for line in cpu_file.read_text().splitlines()
                if line.startswith('model name')), None) if cpu_file.exists() else None
    return {
        'status': 'all assertions passed',
        'scope': 'exact finite supplied-row collision stage and guard-product benchmark; no complete unknown-RSA benchmark',
        'hardware': {'cpu': cpu, 'logical_cpus': os.cpu_count(), 'platform': platform.platform(), 'python': sys.version,
                     'timing': 'one perf_counter wall-time pass without tracemalloc; separate traced memory passes',
                     'memory': 'additional Python-traced allocations during each call; excludes native/interpreter/RSS'},
        'checks': {'polynomials': polynomials, 'polynomial_seconds': polynomial_seconds,
                   'guards': guards, 'guard_seconds': guard_seconds,
                   'accepted_indices': indices, 'accepted_index_seconds': index_seconds},
        'collisions': collisions, 'guard_benchmarks': benchmarks,
        'reproduce': 'python problems/rsa/code/atlas-maps/check_hh_collision.py',
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run()
    result['source_bytes'] = sum((Path(__file__).parent / name).stat().st_size
                                   for name in ('hh_collision.py', 'check_hh_collision.py'))
    encoded = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(encoded)
    else:
        print(encoded, end='')
