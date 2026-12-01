#!/usr/bin/env python3
"""Independent correctness, synthetic complementarity, and public challenge probes.

Synthetic factor labels exist only in this harness, after query inputs have
been generated. search_multipliers receives N and a fixed public policy only.
No benchmark is presented as evidence of general-purpose RSA factoring speed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
import platform
import random
import sys
from time import perf_counter

from multiplier_search import ATLAS, DEFAULT_MULTIPLIERS, StreamingIndex, extract_sum, search_multipliers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--challenges', type=Path)
    parser.add_argument('--challenge-steps', type=int, default=1 << 20)
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    begin = perf_counter()
    shared = StreamingIndex()
    record = {'environment': {'python': sys.version, 'platform': platform.platform()},
              'policy': {'multipliers': list(DEFAULT_MULTIPLIERS),
                         'synthetic_half_sum_steps': 4096,
                         'challenge_half_sum_steps': args.challenge_steps,
                         'seed': 202612010735},
              'source_sha256': hashlib.sha256(Path(__file__).with_name('multiplier_search.py').read_bytes()).hexdigest(),
              'source_hashes': {str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in
                                (Path(__file__).with_name('multiplier_search.py'),
                                 ATLAS/'sum_extraction.py',ATLAS/'progression_fibers.py',
                                 ATLAS/'power_fiber_search.py')},
              'shared_index': {'build_ns': shared.build_ns,
                               'diagnostics_ns': shared.diagnostics_ns,
                               'serialized_bytes': shared.serialized_bytes},
              'finite_checks': {}, 'synthetic': [], 'challenges': []}
    checked = 0
    for n in range(5, 502, 2):
        multipliers = (1, 3, 5, 7, 9, 15, 21)
        out = search_multipliers(n, multipliers=multipliers, half_sum_steps=24,
                                 max_blocks=None, blocks_per_multiplier=None,
                                 max_squares=None, shared=shared)
        expected = any(1 < gcd(n, k) < n for k in multipliers)
        for k in multipliers:
            x = k*n
            low = isqrt(x)+int(isqrt(x)**2<x)
            high = min(low+23, (n-1)//2)
            for a in range(low, high+1):
                d = a*a-x
                root = isqrt(d)
                if root*root == d:
                    divisor = gcd(a-root, n)
                    assert 1 < divisor < n, (n, k, a, 'guard theorem')
                    expected = True
        assert (out['status']=='factor') == expected, (n, out, expected)
        if out['pair']:
            q,p = out['pair']
            assert 1 < q <= p < n and q*p == n
        else:
            assert out['status']=='exhausted' and out['all_windows_complete']
        for window in out['windows']:
            if window['status'] not in ('exhausted', 'unknown'):
                continue
            low, high = map(int, window['half_sum_interval'])
            claimed = min(high, int(window['covered_sum_through'])//2)
            target = int(window['target'])
            for a in range(low, claimed+1):
                d = a*a-target
                assert isqrt(d)**2 != d, (n, window['multiplier'], a, 'coverage')
        checked += 1
    budget_checks = 0
    for n in (101*137, 1009*1601, 10007*17011, 1_000_003*1_700_009):
        for block_cap in (0, 1, 2, 5):
            for square_cap in (0, 1, 3):
                out = search_multipliers(n, half_sum_steps=1 << 16,
                                         max_blocks=block_cap, blocks_per_multiplier=2,
                                         max_squares=square_cap, shared=shared)
                assert out['blocks'] <= block_cap and out['square_tests'] <= square_cap
                if out['pair']:
                    assert out['pair'][0]*out['pair'][1] == n
                budget_checks += 1
    offset_checks = 0
    for n in range(5, 202, 2):
        multipliers = (1,3,5,7,9,15,21)
        for offset in (1,17):
            out = search_multipliers(n,multipliers=multipliers,half_sum_steps=24,
                                     half_sum_offset=offset,max_blocks=None,
                                     blocks_per_multiplier=None,max_squares=None,shared=shared)
            expected = any(1<gcd(n,k)<n for k in multipliers)
            for k in multipliers:
                target = k*n
                root = isqrt(target)
                low = root+int(root*root<target)+offset
                high = min(low+23,(n-1)//2)
                for a in range(low,high+1):
                    d = a*a-target
                    expected |= isqrt(d)**2==d
            assert (out['status']=='factor')==expected,(n,offset,out)
            for w in out['windows']:
                if w['status'] not in ('exhausted','unknown'):
                    continue
                assert w['weighted_gap_squared_excluded_through'] is None
                low,high = map(int,w['half_sum_interval'])
                covered = min(high,int(w['covered_sum_through'])//2)
                interval = w['weighted_gap_squared_excluded_interval']
                if covered>=low:
                    assert list(map(int,interval))==[4*(low*low-int(w['target'])),
                                                     4*(covered*covered-int(w['target']))]
                    for a in range(low,covered+1):
                        d = a*a-int(w['target'])
                        assert isqrt(d)**2!=d
            offset_checks += 1
    record['finite_checks'] = {'small_odd_inputs': checked,
                               'global_budget_checks': budget_checks,
                               'offset_window_checks': offset_checks,
                               'status': 'passed'}

    # Deliberately structured, separately identified ratios demonstrate the
    # additional geometry of multiplier windows. The query policy is fixed.
    from sympy import nextprime
    rng = random.Random(record['policy']['seed'])
    gen_start = perf_counter()
    corpus = []
    for factor_bits in (32, 48, 128, 256, 512, 1024):
        for numerator, denominator in ((5,3),(7,5)):
            q = int(nextprime((1 << (factor_bits-1)) | rng.getrandbits(factor_bits-1)))
            p = int(nextprime(numerator*q//denominator))
            corpus.append(('near_rational', p*q, p, q, [numerator,denominator]))
    for _ in range(12):
        q = int(nextprime((1 << 47) | rng.getrandbits(47)))
        p = int(nextprime(rng.randrange(q+1,2*q-1)))
        corpus.append(('independent_balanced', p*q, p, q, None))
    record['input_generation_seconds'] = perf_counter()-gen_start
    for geometry,n,p,q,ratio in corpus:
        root = isqrt(n)
        root += root*root<n
        baseline = extract_sum(n, 2*root, 2*(root+4095), shared=shared,
                               max_blocks=128, max_squares=1024)
        out = search_multipliers(n, half_sum_steps=4096, max_blocks=4096,
                                 blocks_per_multiplier=128, max_squares=1024, shared=shared)
        if out['pair']:
            assert set(out['pair']) == {p,q}
        record['synthetic'].append({'geometry': geometry, 'N':str(n),
                                    'actual_bits':n.bit_length(), 'p':str(p), 'q':str(q),
                                    'generation_ratio':ratio, 'ordinary_window':baseline,
                                    'multiplier_search':out})
        print(json.dumps({'geometry':geometry,'bits':n.bit_length(),
                          'ordinary':baseline['status'],'multiplier':out['status'],
                          'k':out['multiplier']}), flush=True)

    if args.challenges:
        archive = json.loads(args.challenges.read_text())
        unique = {}
        for item in archive['queries']:
            unique.setdefault(item['N'], item.get('label', item.get('challenge', item.get('name'))))
        for decimal, name in unique.items():
            n = int(decimal)
            out = search_multipliers(n, half_sum_steps=args.challenge_steps,
                                     max_blocks=8192, blocks_per_multiplier=256,
                                     max_squares=10_000, shared=shared)
            out['challenge_name'] = name
            record['challenges'].append(out)
            print(json.dumps({'challenge':name,'bits':n.bit_length(),'status':out['status'],
                              'blocks':out['blocks'],'square_tests':out['square_tests']}),flush=True)
            if out['status']=='factor':
                record['actual_challenge_factor_found'] = {'N':decimal,'pair':list(map(str,out['pair']))}
                record['elapsed_seconds'] = perf_counter()-begin
                args.output.write_text(json.dumps(record,indent=2)+'\n')
                print('STOP: VERIFIED ARCHIVED CHALLENGE FACTOR', record['actual_challenge_factor_found'],flush=True)
                return
    record['summary'] = {
        'near_rational_recovered':sum(x['geometry']=='near_rational' and x['multiplier_search']['status']=='factor' for x in record['synthetic']),
        'independent_balanced_recovered':sum(x['geometry']=='independent_balanced' and x['multiplier_search']['status']=='factor' for x in record['synthetic']),
        'ordinary_near_rational_recovered':sum(x['geometry']=='near_rational' and x['ordinary_window']['status']=='factor' for x in record['synthetic']),
        'challenge_inputs':len(record['challenges']),
        'challenge_factors':sum(x['status']=='factor' for x in record['challenges']),
        'challenge_completed_windows':sum(w['complete'] for x in record['challenges'] for w in x['windows']),
        'challenge_attempted_windows':sum(len(x['windows']) for x in record['challenges']),
        'challenge_square_tests':sum(x['square_tests'] for x in record['challenges']),
    }
    record['elapsed_seconds'] = perf_counter()-begin
    args.output.write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record['summary'],indent=2))


if __name__ == '__main__':
    main()
