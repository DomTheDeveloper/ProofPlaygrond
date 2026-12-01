#!/usr/bin/env python3
"""Public-input odd-multiplier windows backed by the streaming residue engine.

For each declared odd multiplier k, search U*V=k*N near U=V and recover a
factor of N by gcd. This is a bounded Fermat/Lehman-style complement, not a
general fast factoring claim. No true factors, ratio hints, or private labels
are accepted. Each exclusion concerns its own multiplier window only.

If k=a*b, a genuine pair (p,q) produces U=a*p, V=b*q. The window can therefore
recover factors whose ratio is near b/a even when ordinary Fermat misses them.
The multiplier list and all budgets are chosen without the factor labels.
"""
from __future__ import annotations

import argparse
import json
from math import gcd, isqrt
from pathlib import Path
import resource
import sys
from time import perf_counter_ns

ATLAS = Path(__file__).resolve().parents[1] / 'atlas-maps'
if str(ATLAS) not in sys.path:
    sys.path.insert(0, str(ATLAS))
from sum_extraction import StreamingIndex, extract_sum


DEFAULT_MULTIPLIERS = tuple(range(1, 64, 2))


def _integer(value, name, minimum):
    if not isinstance(value, int) or isinstance(value, bool) or value < minimum:
        raise ValueError(f'{name} must be an integer >= {minimum}')


def _budget(value, name):
    if value is not None:
        _integer(value, name, 0)


def search_multipliers(n, *, multipliers=DEFAULT_MULTIPLIERS,
                       half_sum_steps=1 << 24, half_sum_offset=0, max_blocks=4096,
                       blocks_per_multiplier=256, max_squares=10_000,
                       shared=None, warmup_blocks=1):
    """Search public odd multipliers with global block and exact-check budgets.

    Windows begin at ceil(sqrt(k*N))+half_sum_offset and contain half_sum_steps
    integer positions, clipped to 2*half_sum < N+1. The clipping
    guarantees that every verified split U*V=k*N in a searched window yields
    a proper gcd with N. All query inputs are public.

    max_blocks and max_squares are global; blocks_per_multiplier is a fair
    per-route cap. A capped route can be followed by another route. A final
    'exhausted' means all declared nonempty windows were completely searched;
    'unknown' means at least one budget prevented completeness. Neither
    status excludes factors outside these multiplier windows.

    Pass a shared StreamingIndex to amortize construction across queries.
    Its recipe build cost remains reported; charged build is zero when supplied.
    Timings are nanoseconds. RSS is the Linux whole-process high-water mark.
    """
    _integer(n, 'N', 4)
    _integer(half_sum_steps, 'half_sum_steps', 1)
    _integer(half_sum_offset, 'half_sum_offset', 0)
    _integer(warmup_blocks, 'warmup_blocks', 0)
    for value, name in ((max_blocks, 'max_blocks'),
                        (blocks_per_multiplier, 'blocks_per_multiplier'),
                        (max_squares, 'max_squares')):
        _budget(value, name)
    multipliers = tuple(multipliers)
    if not multipliers:
        raise ValueError('at least one declared multiplier is required')
    for k in multipliers:
        _integer(k, 'multiplier', 1)
        if k % 2 == 0:
            raise ValueError('multipliers must be odd')
    if len(set(multipliers)) != len(multipliers):
        raise ValueError('multipliers must be distinct')

    started = perf_counter_ns()
    setup_ns = verify_ns = charged_build_ns = 0
    result = {
        'status': 'unknown', 'N': str(n), 'bits': n.bit_length(), 'pair': None,
        'route': None, 'multiplier': None, 'declared_multipliers': list(multipliers),
        'half_sum_steps': half_sum_steps, 'half_sum_offset': half_sum_offset,
        'max_blocks': max_blocks,
        'blocks_per_multiplier': blocks_per_multiplier, 'max_squares': max_squares,
        'blocks': 0, 'square_tests': 0, 'windows': [],
        'unsearched_multipliers': [], 'all_windows_complete': False,
        'coverage_scope': 'Each window concerns U*V=k*N and U+V, not the original p+q.',
    }
    def finish(status, pair=None, route=None, multiplier=None):
        elapsed = perf_counter_ns() - started
        result.update(status=status, pair=pair, route=route, multiplier=multiplier,
                      charged_build_ns=charged_build_ns, setup_ns=setup_ns,
                      verify_ns=verify_ns,
                      online_ns=max(0, elapsed-charged_build_ns-setup_ns-verify_ns),
                      total_ns=elapsed,
                      peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                      shared_index_build_ns=shared.build_ns if shared is not None else 0,
                      index_serialized_bytes=shared.serialized_bytes if shared is not None else 0,
                      index_python_graph_bytes=shared.python_graph_bytes if shared is not None else 0)
        result['cost_record'] = {
            'T_build_ns': charged_build_ns, 'T_setup_ns': setup_ns,
            'T_online_ns': result['online_ns'], 'T_verify_ns': verify_ns,
            'S_index_serialized_bytes': result['index_serialized_bytes'],
            'S_peak_process_rss_kib': result['peak_rss_kib'],
        }
        return result

    if n % 2 == 0:
        tick = perf_counter_ns()
        pair = (2, n//2)
        assert 1 < pair[0] < n and pair[0]*pair[1] == n
        verify_ns += perf_counter_ns()-tick
        return finish('factor', pair, 'even')

    # Public cheap gcd probes occur before index construction. They are setup
    # work outside the block/square budgets; their number is exactly the list size.
    for k in multipliers:
        tick = perf_counter_ns()
        divisor = gcd(k, n)
        setup_ns += perf_counter_ns()-tick
        if 1 < divisor < n:
            tick = perf_counter_ns()
            pair = tuple(sorted((divisor, n//divisor)))
            assert pair[0]*pair[1] == n
            verify_ns += perf_counter_ns()-tick
            return finish('factor', pair, 'multiplier_gcd', k)

    if shared is None:
        tick = perf_counter_ns()
        shared = StreamingIndex()
        charged_build_ns = perf_counter_ns()-tick

    complete = True
    for index, k in enumerate(multipliers):
        tick = perf_counter_ns()
        target = k*n
        lower_a = isqrt(target)
        lower_a += lower_a*lower_a < target
        lower_a += half_sum_offset
        upper_a = min(lower_a+half_sum_steps-1, (n-1)//2)
        setup_ns += perf_counter_ns()-tick
        if upper_a < lower_a:
            result['windows'].append({
                'multiplier': k, 'target': str(target), 'status': 'empty',
                'half_sum_interval': [str(lower_a), str(upper_a)],
                'complete': True, 'blocks': 0, 'square_tests': 0,
                'reason': 'No half-sum satisfies the public U+V < N+1 guard.'})
            continue
        remaining_blocks = None if max_blocks is None else max_blocks-result['blocks']
        remaining_squares = None if max_squares is None else max_squares-result['square_tests']
        if remaining_blocks == 0 or remaining_squares == 0:
            result['unsearched_multipliers'] = list(multipliers[index:])
            complete = False
            break
        route_blocks = blocks_per_multiplier
        if remaining_blocks is not None:
            route_blocks = remaining_blocks if route_blocks is None else min(route_blocks, remaining_blocks)
        out = extract_sum(target, 2*lower_a, 2*upper_a, shared=shared,
                          max_blocks=route_blocks, max_squares=remaining_squares,
                          warmup_blocks=warmup_blocks)
        setup_ns += out['setup_ns']
        verify_ns += out['verify_ns']
        result['blocks'] += out['blocks']
        result['square_tests'] += out['square_tests']
        covered_a = int(out['covered_sum_through'])//2
        window = dict(out)
        excluded_gap_interval = (
            [str(4*(lower_a*lower_a-target)), str(4*(covered_a*covered_a-target))]
            if out['status'] != 'factor' and covered_a >= lower_a else None)
        window.update(multiplier=k, target=str(target),
                      complete=out['status']=='exhausted',
                      half_sum_offset=half_sum_offset,
                      weighted_gap_squared_excluded_interval=excluded_gap_interval,
                      weighted_gap_squared_excluded_through=(
                          str(4*(covered_a*covered_a-target))
                          if half_sum_offset == 0 and excluded_gap_interval else None))
        result['windows'].append(window)
        if out['status'] == 'factor':
            tick = perf_counter_ns()
            u, v = out['pair']
            if u*v != target or not 2*lower_a <= u+v <= 2*upper_a:
                raise AssertionError('underlying split failed independent product/window verification')
            divisor = gcd(u, n)
            if not 1 < divisor < n:
                # The strict sum guard proves this impossible; never turn a
                # failed check into a claimed factor or an exclusion certificate.
                raise AssertionError('split failed proper-gcd theorem')
            pair = tuple(sorted((divisor, n//divisor)))
            if pair[0]*pair[1] != n:
                raise AssertionError('candidate factor product failed')
            verify_ns += perf_counter_ns()-tick
            result['scaled_pair'] = [str(u), str(v)]
            return finish('factor', pair, 'multiplier_window', k)
        if out['status'] != 'exhausted':
            complete = False
    result['all_windows_complete'] = complete
    return finish('exhausted' if complete else 'unknown')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('N', type=int)
    parser.add_argument('--multipliers', type=int, nargs='+', default=DEFAULT_MULTIPLIERS)
    parser.add_argument('--half-sum-steps', type=int, default=1 << 24)
    parser.add_argument('--half-sum-offset', type=int, default=0,
                        help='start this many half-sum positions above ceil(sqrt(k*N))')
    parser.add_argument('--max-blocks', type=int, default=4096)
    parser.add_argument('--blocks-per-multiplier', type=int, default=256)
    parser.add_argument('--max-squares', type=int, default=10_000)
    args = parser.parse_args()
    print(json.dumps(search_multipliers(args.N, multipliers=args.multipliers,
                                       half_sum_steps=args.half_sum_steps,
                                       half_sum_offset=args.half_sum_offset,
                                       max_blocks=args.max_blocks,
                                       blocks_per_multiplier=args.blocks_per_multiplier,
                                       max_squares=args.max_squares), indent=2))


if __name__ == '__main__':
    main()
