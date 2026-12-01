"""Independent exact checks of actual-row occupancy/barrier identities.

Uses the public-input row generator only as a source of rows.  All structural
identities, progression counts, nonprimitive variants and local pair checks
below are recomputed here, without importing the shared mask/collision code.
"""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import argparse
import platform
import resource
from time import perf_counter
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hh_coverage import generate_cover


def ceildiv(a, b):
    return -((-a) // b)


def local_image(N, a, b, ell):
    return {(a * (N * pow(x, -1, ell) % ell) + b * x) % ell
            for x in range(1, ell)}


def unit_count_progression(first, step, count, primes):
    L = prod(primes)
    actual = sum(gcd(first + step * i, L) == 1 for i in range(count))
    phi = prod(ell - 1 for ell in primes)
    assert abs(actual * L - count * phi) <= (1 << len(primes)) * L
    return actual, L, phi


def optimal_span(windows, L):
    # windows = (start residue, positive integer length)
    rows = sorted(windows)
    best = None
    for at, (anchor, _) in enumerate(rows):
        if at and rows[at - 1][0] == anchor:
            continue
        ends = [r + (L if r < anchor else 0) + length - 1
                for r, length in rows]
        value = max(ends) - anchor
        best = value if best is None else min(best, value)
    return best


def main():
    parser=argparse.ArgumentParser();parser.add_argument("--output");args=parser.parse_args()
    started=perf_counter()
    inputs = [
        (77, 3, 2), (247, 5, 3), (47897, 15, 8), (65537, 1, 3),
        (100160063, 3, 12), (577208518057, 5, 20),
        (1000000007, 30, 5), (1000036000099, 30, 100),
    ]
    totals = {'rows': 0, 'primitive_identities': 0, 'product_envelopes': 0,
              'axis_rows': 0, 'forced_cells': 0, 'axis_mask_checks': 0,
              'nonprimitive_variants': 0, 'variant_witness_checks': 0,
              'unit_progression_counts': 0, 'phase_optimization_checks': 0}
    cohorts = []
    for N, m, m0 in inputs:
        cover = generate_cover(N, m=m, m0=m0, max_rows=100000,
                               max_intervals=20000, skip_empty=False)
        K = m * m0
        primes = tuple(ell for ell in (3, 5, 7, 11) if gcd(ell, N * m) == 1)
        product_values = set()
        starts = sorted({r.sigma0 for r in cover.rows})
        for row in cover.rows:
            a, b, s = row.a, row.b, row.sigma0
            assert gcd(a, b) == gcd(a, m)
            assert b != 0
            assert gcd(gcd(a, b), prod(primes)) == 1
            totals['primitive_identities'] += 1
            X, Y = N * a, m0 * (s * s * b - N * a)
            norm_sq = X * X + Y * Y
            determinant = N * K * s * s
            assert 3 * norm_sq * norm_sq <= 4 * determinant * determinant
            # A rational consequence of the sharp eigenvalue envelope:
            # eta=2/sqrt(3)<6/5 and sqrt(1+z)<1+z/2 for z>0.
            assert 10 * m0 * a * b > -3 * m
            assert 10 * m0 * a * b < 12 * m * m0 * m0 + 3 * m
            if m0 >= m:
                assert a * b >= 0
            totals['product_envelopes'] += 1
            product_values.add(a * b)
            if K * s * s < N:
                assert (a, b) == (0, m)
                totals['axis_rows'] += 1
            if a == 0:
                assert b == m
            totals['rows'] += 1

        forced = [s for s in starts if 4 * K * s * s < N]
        record = {'N': N, 'm': m, 'm0': m0, 'K': K,
                  'generated_rows': len(cover.rows),
                  'distinct_integer_products': len(product_values),
                  'fresh_primes': primes,
                  'lambda': cover.lambda_}
        if forced:
            s = max(forced)
            selected = [r for r in cover.rows if r.sigma0 == s]
            successor = selected[0].next_sigma0
            assert 16 * K * s * s >= N
            assert 4 * K * successor * successor >= N
            assert successor <= 2 * s
            per_sigma = []
            for row in selected:
                assert (row.a, row.b) == (0, m)
                first = s + ((row.sigma - s) % m)
                last = successor - 1 - ((successor - 1 - row.sigma) % m)
                M = max(0, (last - first) // m + 1)
                assert M >= (successor - s) // m
                assert (M + 1) * K >= s
                C, L, phi = unit_count_progression(first, m, M, primes)
                totals['unit_progression_counts'] += 1
                accepted = [first + m * i for i in range(M)
                            if gcd(first + m * i, L) == 1]
                indices = []
                for x in accepted:
                    u = row.b * x
                    assert (u - row.j) % row.step == 0
                    i = (u - row.j) // row.step
                    assert 0 <= i <= 2 * cover.lambda_
                    indices.append(i)
                    for ell in primes:
                        assert u % ell in local_image(N, row.a, row.b, ell)
                        totals['axis_mask_checks'] += 1
                assert len(set(indices)) == C
                per_sigma.append({'sigma': row.sigma, 'positions': M,
                                  'unit_survivors': C,
                                  'expected_density_count': str(Fraction(M * phi, L))})
                # Independently exercise every nonprimitive/signed axis vector
                # allowed by the actual HH shortness inequalities at this cell.
                for t in range(-8, 9):
                    if t == 0:
                        continue
                    b = t * m
                    if b * b * s * s * m0 > 4 * N * m:
                        continue
                    tau = b * row.sigma % (m * m)
                    j = (m * m) * ((b * s) // (m * m) - cover.lambda_) + tau
                    variant_indices = []
                    for x in accepted:
                        u = b * x
                        assert (u - j) % (m * m) == 0
                        i = (u - j) // (m * m)
                        assert 0 <= i <= 2 * cover.lambda_
                        variant_indices.append(i)
                        for ell in primes:
                            assert u % ell in local_image(N, 0, b, ell)
                        totals['variant_witness_checks'] += 1
                    assert len(set(variant_indices)) == C
                    totals['nonprimitive_variants'] += 1
                totals['forced_cells'] += 1
            record['last_forced_axis_cell'] = {
                'sigma0': s, 'next_sigma0': successor,
                'entirely_above_cube_root': s ** 3 > N,
                'entirely_below_square_root': successor ** 2 <= N,
                'rows': per_sigma,
            }
        upper_starts = [s for s in starts if 16 * s * s >= N and 4 * s * s < N]
        if N >= 256 and 4 * m0 * m0 <= N:
            assert 8 * len(upper_starts) >= m0
        record['upper_band_cell_count'] = len(upper_starts)
        cohorts.append(record)

    # Direct inclusion-exclusion discrepancy checks at negative and positive
    # starts, unrelated to generated cells.
    for primes in ((3,), (3, 5), (5, 7, 11), (3, 5, 7, 11)):
        L = prod(primes)
        for step in (1, 2, 13):
            if gcd(step, L) != 1:
                continue
            for first in (-137, -1, 0, 1, 251):
                for M in (0, 1, 2, 17, 200):
                    unit_count_progression(first, step, M, primes)
                    totals['unit_progression_counts'] += 1

    # Independent brute lift oracle for unequal-length phase windows.
    for L in (3, 5, 7):
        for residues in product(range(L), repeat=3):
            lengths = (1 + residues[0] % 4, 2 + residues[1] % 3,
                       1 + residues[2] % 5)
            windows = tuple(zip(residues, lengths))
            answer = optimal_span(windows, L)
            brute = None
            for lifts in product((-1, 0, 1), repeat=3):
                starts = [r + L * shift for r, shift in zip(residues, lifts)]
                span = max(s + length - 1 for s, length in zip(starts, lengths)) - min(starts)
                brute = span if brute is None else min(brute, span)
            assert answer == brute
            totals['phase_optimization_checks'] += 1
    result = {'status': 'passed', 'counts': totals, 'cohorts': cohorts,
              'scope': 'Exact finite identity checks; not an empirical exponent or general factoring lower bound.'}
    elapsed=perf_counter()-started
    cpu=next((line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), 'unknown')
    result['hardware']={'python':platform.python_version(),'platform':platform.platform(),'cpu':cpu}
    result['cost_record']={'T_build':0,'T_setup':0,'T_online':0,'T_verify_seconds':elapsed,'S_index_bytes':0,'S_peak_rss_KiB':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    if args.output:
        Path(args.output).write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps({'status':'passed','counts':totals,'output':args.output,'elapsed_seconds':elapsed}))
    else:
        print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
