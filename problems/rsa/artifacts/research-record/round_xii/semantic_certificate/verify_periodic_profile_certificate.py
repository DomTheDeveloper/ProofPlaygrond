"""Exact bounded checks for a supplied periodic-profile certificate.

This validates supplied integer data. It does not construct an arithmetic
profile, recover factors, accept command-line targets, or access a network.
The only large numerical example is a transparent constructed square.
"""

from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import random
import time


def polynomial_value(coefficients, t):
    a, b, c = coefficients
    return (a * t + b) * t + c


def minimum_candidates(coefficients, upper):
    assert upper >= 0
    a, b, _ = coefficients
    candidates = {0, upper}
    if a > 0:
        numerator, denominator = -b, 2 * a
        lower_vertex = numerator // denominator
        upper_vertex = -((-numerator) // denominator)
        candidates.add(max(0, min(upper, lower_vertex)))
        candidates.add(max(0, min(upper, upper_vertex)))
    return sorted(candidates)


def quadratic_minimum(coefficients, upper):
    candidates = minimum_candidates(coefficients, upper)
    value, position = min((polynomial_value(coefficients, t), t)
                          for t in candidates)
    return value, position, len(candidates)


def certificate(numerator, start, initial, base, repetitions, tail=0):
    """Verify the supplied profile on its complete domain, without expansion."""
    if numerator < 0 or start < 1 or not base or repetitions < 0:
        raise ValueError('invalid supplied data')
    m = len(base)
    if not 0 <= tail < m:
        raise ValueError('tail must be a proper prefix of the base')
    if not all(isinstance(x, int) for x in base):
        raise ValueError('increments must be integers')
    total = sum(base)
    prefix = 0
    checks = 0
    witnesses = []
    for j, increment in enumerate(base):
        upper = repetitions - 1 + int(j < tail)
        if upper >= 0:
            a, b = start + j, initial - prefix
            lower_slack = (m * total, a * total - m * b,
                           numerator - a * b)
            upper_slack = (-m * total, m * (b + 1) - a * total,
                           a * (b + 1) - numerator - 1)
            for kind, coefficients in [('lower', lower_slack),
                                       ('upper', upper_slack)]:
                value, t, evaluations = quadratic_minimum(coefficients, upper)
                checks += evaluations
                if value < 0:
                    coordinate = m * t + j
                    x = start + coordinate
                    q = initial - prefix - t * total
                    witnesses.append({'kind': kind, 'coordinate': coordinate,
                                      'x': x, 'predicted_quotient': q,
                                      'slack': value})
        prefix += increment
    return {'valid': not witnesses, 'length': m * repetitions + tail,
            'evaluations': checks, 'witnesses': witnesses}


def literal_profile_check(numerator, start, initial, base, repetitions, tail):
    increments = base * repetitions + base[:tail]
    prefix = 0
    valid = True
    for i, increment in enumerate(increments):
        if initial - prefix != numerator // (start + i):
            valid = False
        prefix += increment
    return valid


def main():
    started = time.perf_counter()
    rng = random.Random(20261203)
    counts = {'quadratic_minima': 0, 'quadratic_maxima': 0,
              'literal_profile_comparisons': 0, 'valid_profiles': 0,
              'invalid_profiles': 0, 'negative_slack_witnesses': 0,
              'partial_profiles': 0, 'zero_total_profiles': 0,
              'negative_total_profiles': 0, 'empty_profiles': 0,
              'closed_form_large_checks': 0}

    for a in range(-5, 6):
        for b in range(-9, 10):
            for c in [-7, 0, 11]:
                coefficients = (a, b, c)
                for upper in range(16):
                    got, where, _ = quadratic_minimum(coefficients, upper)
                    values = [polynomial_value(coefficients, t)
                              for t in range(upper + 1)]
                    assert got == min(values) == values[where]
                    counts['quadratic_minima'] += 1
                    negative = tuple(-x for x in coefficients)
                    got, where, _ = quadratic_minimum(negative, upper)
                    assert -got == max(values) == values[where]
                    counts['quadratic_maxima'] += 1

    fixtures = []
    # A first supplied copy is obtained from bounded literal arithmetic;
    # further copies test whether the proposed period really remains valid.
    for numerator in [0, 1, 17, 64, 100, 286, 997]:
        for start in [1, 2, 7, 10, 25]:
            for m in range(1, 6):
                quotients = [numerator // (start + j) for j in range(m + 1)]
                base = [quotients[j] - quotients[j + 1] for j in range(m)]
                for repetitions in range(5):
                    for tail in range(m):
                        fixtures.append((numerator, start, quotients[0], base,
                                         repetitions, tail))
    for _ in range(1200):
        m = rng.randrange(1, 7)
        fixtures.append((rng.randrange(1001), rng.randrange(1, 26),
                         rng.randrange(-10, 81),
                         [rng.randrange(-3, 6) for _ in range(m)],
                         rng.randrange(9), rng.randrange(m)))

    for args in fixtures:
        result = certificate(*args)
        assert result['valid'] == literal_profile_check(*args)
        counts['literal_profile_comparisons'] += 1
        counts['valid_profiles' if result['valid'] else 'invalid_profiles'] += 1
        numerator, start, initial, base, repetitions, tail = args
        counts['partial_profiles'] += int(tail > 0)
        counts['zero_total_profiles'] += int(sum(base) == 0)
        counts['negative_total_profiles'] += int(sum(base) < 0)
        counts['empty_profiles'] += int(result['length'] == 0)
        assert result['evaluations'] <= 6 * len(base)
        for witness in result['witnesses']:
            assert witness['predicted_quotient'] != numerator // witness['x']
            assert witness['slack'] < 0
            counts['negative_slack_witnesses'] += 1

    # Full supplied data, including a trailing partial copy.
    good = certificate(286, 10, 28, [2, 3, 1], 1, 1)
    bad = certificate(286, 10, 28, [3, 1, 2], 1, 1)
    assert good['valid'] and not bad['valid']

    # Transparent constructed square; no large domain is expanded.
    parameter = 2**80
    root = parameter**2 + parameter + 1
    numerator = root**2
    result = certificate(numerator, root - parameter, root + parameter,
                         [1], parameter + 1)
    assert result['valid'] and result['length'] == parameter + 1
    assert result['evaluations'] <= 6
    for i in [0, 1, parameter//2, parameter-1, parameter]:
        j = parameter - i
        x, q = root - j, root + j
        assert numerator - x*q == j*j
        assert x*(q+1)-numerator-1 == root-j-j*j-1 >= 0
        assert numerator // x == q
        counts['closed_form_large_checks'] += 1
    assert isqrt(numerator) == root

    report = {'status': 'all assertions passed',
              'scope': 'validator of supplied periodic integer profiles',
              'counts': counts,
              'small_semantic_example': {'valid': good, 'invalid': bad},
              'large_example': {'construction_parameter_bits': parameter.bit_length(),
                                'numerator_bits': numerator.bit_length(),
                                'is_constructed_square': True,
                                'represented_coordinates': str(parameter+1),
                                'base_length': 1,
                                'polynomial_evaluations': result['evaluations'],
                                'large_domain_enumerated': False},
              'not_established': 'an N-only profile constructor, a general grammar semantic verifier, or factor recovery',
              'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
              'elapsed_seconds': round(time.perf_counter()-started, 6)}
    output = Path(__file__).with_name('periodic_profile_certificate_results.json')
    output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
