"""Fixed, bounded checks of Ramanujan-prefix identities.

All fixtures are supplied factorizations of small integers. There is no target
argument, factor-recovery interface, network access, or unknown-integer search.
The output records identities and error enclosures, not a factoring benchmark.
"""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import prod
from pathlib import Path
import json
import platform
import time


def small_mobius_table(limit):
    values = [1] * (limit + 1)
    values[0] = 0
    prime = [True] * (limit + 1)
    prime[0] = prime[1] = False
    for p in range(2, limit + 1):
        if not prime[p]:
            continue
        for j in range(p, limit + 1, p):
            values[j] *= -1
        for j in range(p * p, limit + 1, p * p):
            values[j] = 0
        for j in range(2 * p, limit + 1, p):
            prime[j] = False
    return values


def divisors_from_supplied_factors(factors):
    support = {1}
    for p in factors:
        support |= {d * p for d in tuple(support)}
    return tuple(sorted(support))


def c_from_supplied_support(index, support, mu):
    return sum(d * mu[index // d] for d in support if index % d == 0)


def rational(value):
    return {"numerator": value.numerator, "denominator": value.denominator}


def main():
    started = time.perf_counter()
    limit = 96
    fixtures = [(), (2,), (3,), (2, 2), (2, 3), (2, 2, 5),
                (3, 3, 5), (5, 7), (11, 13), (17, 19), (23, 29)]
    mu = small_mobius_table(limit)
    mobius_prefix = [Fraction(0)]
    for j in range(1, limit + 1):
        mobius_prefix.append(mobius_prefix[-1] + Fraction(mu[j], j * j))

    # Integral-test bounds: partial+1/(M+1) < zeta(2) < partial+1/M.
    zeta_cutoff = 256
    zeta_partial = sum((Fraction(1, j * j) for j in range(1, zeta_cutoff + 1)),
                       Fraction(0))
    zeta_lower = zeta_partial + Fraction(1, zeta_cutoff + 1)
    zeta_upper = zeta_partial + Fraction(1, zeta_cutoff)
    counts = defaultdict(int)
    example_rows = []
    weight_families = [
        lambda q: Fraction(1, q * q),
        lambda q: Fraction(1, q),
        lambda q: Fraction((-1) ** q, q + 1),
    ]

    for factors in fixtures:
        n = prod(factors)
        support = divisors_from_supplied_factors(factors)
        support_set = set(support)
        sigma_over_n = Fraction(sum(support), n)
        coefficients = [0] + [c_from_supplied_support(q, support, mu)
                              for q in range(1, limit + 1)]
        series_prefix = Fraction(0)
        for Q in range(1, limit + 1):
            recovered_indicator = sum(coefficients[d] for d in range(1, Q + 1)
                                      if Q % d == 0)
            assert recovered_indicator == (Q if Q in support_set else 0)
            counts['prefix_inversion_identities'] += 1

            series_prefix += Fraction(coefficients[Q], Q * Q)
            decomposed = sum((mobius_prefix[Q // d] / d
                              for d in support if d <= Q), Fraction(0))
            assert series_prefix == decomposed
            counts['exact_truncated_series_identities'] += 1

            # The finite partial sums and the known divisor support determine
            # this exact algebraic identity for the infinite residual.
            low_divisor_mass = sum((Fraction(1, d) for d in support if d <= Q),
                                   Fraction(0))
            high_divisor_mass = sum((Fraction(1, d) for d in support if d > Q),
                                    Fraction(0))
            assert low_divisor_mass + high_divisor_mass == sigma_over_n
            counts['residual_decomposition_mass_checks'] += 1

            if not factors or Q < min(factors):
                assert series_prefix == mobius_prefix[Q]
                assert coefficients[Q] == mu[Q]
                counts['factor_blind_prefix_checks'] += 1

            # Certified rational enclosure for sigma/n-zeta(2)*S_Q.
            endpoints = [sigma_over_n - zeta_lower * series_prefix,
                         sigma_over_n - zeta_upper * series_prefix]
            radius = 2 * zeta_upper * len(support) / Q
            assert max(abs(x) for x in endpoints) <= radius
            counts['rational_tail_enclosure_checks'] += 1

            for weight in weight_families:
                lhs = sum((weight(q) * coefficients[q] for q in range(1, Q + 1)),
                          Fraction(0))
                rhs = sum((d * sum((mu[m] * weight(d * m)
                                    for m in range(1, Q // d + 1)), Fraction(0))
                           for d in support if d <= Q), Fraction(0))
                assert lhs == rhs
                counts['arbitrary_weight_prefix_identities'] += 1

        if factors:
            supplied_minimum = min(factors)
            assert coefficients[supplied_minimum] - mu[supplied_minimum] == supplied_minimum
            counts['known_first_sensitive_coefficient_checks'] += 1

        if factors in [(11, 13), (17, 19), (23, 29)]:
            Q = 10
            example_rows.append({
                'supplied_factors': factors,
                'n': n,
                'Q': Q,
                'coefficient_prefix': coefficients[1:Q + 1],
                'series_prefix': rational(sum((Fraction(coefficients[q], q*q)
                                              for q in range(1, Q + 1)), Fraction(0))),
                'sigma_over_n': rational(sigma_over_n),
            })

    assert all(row['coefficient_prefix'] == example_rows[0]['coefficient_prefix']
               for row in example_rows)
    assert all(row['series_prefix'] == {'numerator': 9059, 'denominator': 14700}
               for row in example_rows)
    counts['cross_fixture_common_prefix_examples'] = len(example_rows)

    report = {
        'status': 'all assertions passed',
        'scope': 'fixed small supplied-factor fixtures and exact series identities',
        'arithmetic': 'exact integers and fractions; no floating-point checks',
        'fixture_count': len(fixtures),
        'Q_maximum': limit,
        'counts': dict(counts),
        'zeta_enclosure': {'method': 'integral test', 'partial_sum_cutoff': zeta_cutoff,
                           'width': rational(zeta_upper - zeta_lower)},
        'common_prefix_examples': example_rows,
        'python_version': platform.python_version(),
        'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_seconds': round(time.perf_counter() - started, 6),
        'interpretation': 'A prefix-observation theorem and bounded identity checks, not a factoring lower bound or solver.',
    }
    output = Path(__file__).with_name('ramanujan_prefix_results.json')
    output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
