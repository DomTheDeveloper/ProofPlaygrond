"""Independent narrowing checks and declared N-only covering-search workloads.

Benchmark factors are used only to construct/verify synthetic inputs.  The
solver call receives N and the same public options for an entire cohort.
No factor labels, guessed factor windows, or hand-selected rows are supplied.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from math import isqrt
from pathlib import Path
import platform
import random
import resource
from types import SimpleNamespace
import tracemalloc
from time import perf_counter

from hh_cover_solver import run, source_window


def _prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def _next_prime(n):
    while not _prime(n):
        n += 1
    return n


def narrowing_checks():
    rng = random.Random(20261201)
    checked = integer_points = 0
    for _ in range(1200):
        N = rng.randrange(3, 2000)
        a, b = rng.randrange(-8, 9), rng.randrange(-8, 9)
        if a == b == 0:
            b = 1
        first = rng.randrange(2, 20)
        last = rng.randrange(first, 35)
        step = rng.randrange(1, 8)
        tau = rng.randrange(-50, 51)
        row = SimpleNamespace(N=N, a=a, b=b, first_p=first, last_p=last,
                              step=step, tau=tau, empty_cell=False)
        window = (-20000, 20001)
        lo, hi = source_window(row, window)
        assert window[0] <= lo <= hi <= window[1]
        for x in range(first, last + 1):
            value = Fraction(a * N, x) + b * x
            if value.denominator == 1 and (value.numerator - tau) % step == 0:
                i = (value.numerator - tau) // step
                assert lo <= i < hi, (row, lo, hi, x, value)
                integer_points += 1
        if a == 0:
            valid = [(b * x - tau) // step for x in range(first, last + 1)
                     if (b * x - tau) % step == 0]
            if valid:
                assert lo <= min(valid) <= max(valid) < hi
        checked += 1
    return {'signed_extremum_cases': checked, 'independent_integer_points': integer_points}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    started = perf_counter()
    checks = narrowing_checks()
    resource_cases = []
    for options, expected in (
        ({'max_rows': 0}, 'resource_limit'),
        ({'max_intervals': 0}, 'resource_limit'),
        ({'max_babies': 0}, 'resource_limit'),
        ({'m': 100001, 'max_modulus': 100000}, 'resource_limit'),
        ({'primes': (1000003,), 'max_index_cells': 1000}, 'resource_limit'),
        ({'bases': (1,), 'primes': ()}, 'order_search_incomplete'),
        ({'bases': (), 'primes': ()}, 'order_search_incomplete'),
    ):
        result, _ = run(100160063, options)
        assert result['status'] == expected, (options, result['status'])
        assert result['factor_pair'] is None
        resource_cases.append({'options': options, 'status': result['status'],
                               'detail': result.get('detail')})
    huge, _ = run((1 << 1024) + 643, {})
    assert huge['status'] == 'resource_limit'
    resource_cases.append({'N_bits': 1025, 'status': huge['status'], 'detail': huge['detail']})

    generated = [
        ('unequal_32_bit', (_next_prime(3011), _next_prime(1100003))),
        ('balanced_40_bit', (_next_prime(983101), _next_prime(754003))),
        ('balanced_48_bit', (_next_prime(15100003), _next_prime(11600003))),
    ]
    cases = [('example_47897', 47897, (211, 227)),
             ('example_100160063', 100160063, (10007, 10009)),
             ('prime_cube', 101 ** 3, (101, 101 * 101)),
             ('prime_control', 1000000007, None)]
    for name, pair in generated:
        cases.append((name, pair[0] * pair[1], tuple(sorted(pair))))
    assert _prime(1000000007)
    configurations = (
        ('full_shared', {'partition': 'unfiltered', 'narrow': False}),
        ('narrow_shared', {'partition': 'unfiltered', 'narrow': True}),
        ('narrow_hierarchy', {'partition': 'hierarchy', 'narrow': True}),
        ('narrow_shared_m30', {'partition': 'unfiltered', 'narrow': True, 'm': 30}),
    )
    measurements = []
    for name, N, pair in cases:
        for label, options in configurations:
            result, ledger = run(N, options)
            if pair is None:
                assert result['status'] == 'prime', (name, label, result['status'])
            else:
                assert result['status'] == 'factor', (name, label, result['status'])
                p, q = result['factor_pair']
                assert 1 < p <= q < N and p * q == N
            if result.get('collision'):
                metric = result['collision']['metrics']
                certificate = metric['partition_certificate']
                assert metric['baby_entries'] <= certificate['candidate_upper_bound']
                assert certificate['candidate_upper_bound'] <= result['parameters']['J_common_window']
                assert certificate['declared_list_work_bound'] <= result['parameters']['J_common_window'] + 1
            if options['partition'] == 'unfiltered':
                assert result['parameters']['mask_primes_used'] == ()
            measurements.append({'case': name, 'N': N, 'N_bits': N.bit_length(),
                                 'configuration': label, 'options': options,
                                 'expected_split': pair, 'result': result, 'costs': ledger})
    memory = []
    for label, options in configurations:
        tracemalloc.start()
        result, _ = run(100160063, options)
        current, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        assert result['factor_pair'] == (10007, 10009)
        memory.append({'configuration': label, 'N': 100160063,
                       'retained_traced_bytes': current, 'peak_traced_bytes': peak,
                       'scope': 'separate traced call; timings from this memory pass are not used'})
    directory = Path(__file__).resolve().parent
    sources = ('hh_coverage.py', 'hh_partition.py', 'hh_cover_solver.py', 'hh_collision.py')
    cpu = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                if line.startswith('model name')), 'unknown')
    report = {'status': 'passed', 'checks': checks, 'resource_and_order_cases': resource_cases,
              'measurements': measurements, 'memory': memory,
              'protocol': 'one untraced timed call per case/configuration; separate traced memory calls; same public configuration for all cases; no empirical exponent fit',
              'input_construction': 'Synthetic products and public small examples; factors are oracle labels only. Solver input is N plus public options, never factors, rows, or factor windows.',
              'hardware': {'python': platform.python_version(), 'platform': platform.platform(), 'cpu': cpu},
              'source_sha256': {name: hashlib.sha256((directory / name).read_bytes()).hexdigest()
                                for name in sources},
              'elapsed_seconds': perf_counter() - started,
              'process_peak_rss_KiB': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
              'scope': 'N-only finite covering-search validation and declared controlled workloads; no challenge break or improved factoring exponent'}
    text = json.dumps(report, indent=2) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
        print(json.dumps({'status': report['status'], 'checks': checks,
                          'timed_calls': len(measurements), 'output': str(args.output),
                          'elapsed_seconds': report['elapsed_seconds']}))
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
