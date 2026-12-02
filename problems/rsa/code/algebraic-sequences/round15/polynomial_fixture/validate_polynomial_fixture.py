#!/usr/bin/env python3
"""Fixed rational interpolation checks. Public byline: Dom the Developer.

Known forward-generated catalogue labels are supplied to interpolation.
This is not blind factor recovery or a solver benchmark. Only the fixed
catalogues and quadratic example below are checked.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
import platform
import sys
from time import perf_counter


ROOT = Path(__file__).resolve().parent
RSA_ROOT = ROOT.parents[3]
RESULT_DIR = RSA_ROOT / 'artifacts' / 'algebraic-sequences' / 'round15' / 'polynomial_fixture'
CATALOGUE = (2, 3, 5, 7, 11, 13)
QUADRATIC_PRIMES = (23, 29, 31)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def trim(coefficients):
    values = [Fraction(value) for value in coefficients]
    while len(values) > 1 and values[-1] == 0:
        values.pop()
    return values


def add(left, right):
    result = [Fraction(0)] * max(len(left), len(right))
    for index, value in enumerate(left):
        result[index] += value
    for index, value in enumerate(right):
        result[index] += value
    return trim(result)


def scale(polynomial, factor):
    return trim([Fraction(factor) * coefficient for coefficient in polynomial])


def multiply(left, right):
    result = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return trim(result)


def evaluate(polynomial, value):
    result = Fraction(0)
    for coefficient in reversed(polynomial):
        result = result * value + coefficient
    return result


def interpolate(points):
    require(len(points) > 0 and len({x for x, _ in points}) == len(points),
            'Interpolation nodes must be nonempty and distinct.')
    result = [Fraction(0)]
    for index, (x, y) in enumerate(points):
        basis, denominator = [Fraction(1)], Fraction(1)
        for other_index, (other_x, _) in enumerate(points):
            if other_index != index:
                basis = multiply(basis, [-other_x, 1])
                denominator *= x - other_x
        require(denominator != 0, 'Zero Lagrange denominator.')
        result = add(result, scale(basis, Fraction(y) / denominator))
    return trim(result)


def rational_record(value):
    value = Fraction(value)
    return {'numerator': str(value.numerator), 'denominator': str(value.denominator),
            'canonical': str(value), 'numerator_bits': abs(value.numerator).bit_length(),
            'denominator_bits': value.denominator.bit_length()}


def polynomial_record(polynomial):
    polynomial = trim(polynomial)
    records = [dict(exponent=i, **rational_record(c)) for i, c in enumerate(polynomial)]
    degree = -1 if polynomial == [0] else len(polynomial) - 1
    return {'coefficient_order': 'ascending powers of X', 'degree': degree,
            'coefficients': records,
            'max_numerator_bits': max(r['numerator_bits'] for r in records),
            'max_denominator_bits': max(r['denominator_bits'] for r in records),
            'sum_numerator_bits': sum(r['numerator_bits'] for r in records),
            'sum_denominator_bits': sum(r['denominator_bits'] for r in records),
            'bit_length_convention': 'Reduced Fraction coefficients; numerator uses absolute value, zero has 0 bits, denominator is positive. Counts exclude signs/object overhead.'}


def main():
    RESULT_DIR.mkdir(parents=True, exist_ok=True)
    require(len(sys.argv) == 1, 'This fixed fixture accepts no command-line arguments.')
    require(CATALOGUE == (2, 3, 5, 7, 11, 13)
            and QUADRATIC_PRIMES == (23, 29, 31), 'Fixed catalogue changed.')
    for prime in CATALOGUE + QUADRATIC_PRIMES:
        require(2 <= prime <= 31 and all(prime % d for d in range(2, isqrt(prime) + 1)),
                'Expected a fixed prime at most 31.')
    started = perf_counter()
    polynomials, point_sets, catalogue_records = {}, {}, []
    node_evaluations = 0
    for h in range(2, 7):
        primes = CATALOGUE[:h]
        points = [(a * b, Fraction(a)) for a, b in combinations(primes, 2)]
        require(len(points) == h * (h - 1) // 2, 'Wrong catalogue size.')
        polynomial = interpolate(points)
        record = polynomial_record(polynomial)
        require(record['degree'] <= len(points) - 1, 'Interpolation degree bound failed.')
        if h >= 3:
            require(record['degree'] >= h - 1, 'Finite-catalogue degree lower bound failed.')
        checks = []
        for node, expected in points:
            actual = evaluate(polynomial, node)
            require(actual == expected, 'Known catalogue node label not reproduced.')
            checks.append({'node': node, 'known_smaller_prime_label': int(expected),
                           'evaluation': rational_record(actual), 'passed': True})
            node_evaluations += 1
        polynomials[h], point_sets[h] = polynomial, points
        catalogue_records.append({'h': h, 'primes': list(primes),
                                  'node_count': len(points), 'polynomial': record,
                                  'node_evaluations': checks})
    require(node_evaluations == 35, 'Expected 35 catalogue node evaluations.')

    recurrences, new_node_corrections = [], 0
    for h in range(2, 6):
        v = [Fraction(1)]
        for node, _ in point_sets[h]:
            v = multiply(v, [-node, 1])
        new_prime = CATALOGUE[h]
        correction_points, correction_records = [], []
        for old_prime in CATALOGUE[:h]:
            node = old_prime * new_prime
            old_value, vanishing_value = evaluate(polynomials[h], node), evaluate(v, node)
            require(vanishing_value != 0, 'New node collides with an old node.')
            corrected_value = (Fraction(old_prime) - old_value) / vanishing_value
            correction_points.append((node, corrected_value))
            correction_records.append({'new_node': node, 'known_smaller_prime_label': old_prime,
                                       'Q_h_at_node': rational_record(old_value),
                                       'V_h_at_node': rational_record(vanishing_value),
                                       'H_h_required_value': rational_record(corrected_value)})
            new_node_corrections += 1
        correction = interpolate(correction_points)
        require(len(correction) - 1 <= h - 1, 'Correction degree bound failed.')
        rhs = add(polynomials[h], multiply(v, correction))
        require(rhs == polynomials[h + 1], 'Nested recurrence differs at coefficient level.')
        residual = add(rhs, scale(polynomials[h + 1], -1))
        require(residual == [0], 'Recurrence has a nonzero residual.')
        recurrences.append({'h': h, 'new_prime': new_prime,
                            'V_h': polynomial_record(v), 'H_h': polynomial_record(correction),
                            'new_node_corrections': correction_records,
                            'coefficient_identity_matches_direct_Q_h_plus_1': True,
                            'coefficient_residual': [rational_record(c) for c in residual]})
    require(len(recurrences) == 4 and new_node_corrections == 14,
            'Unexpected nested-recurrence fixture count.')

    a, b, c = QUADRATIC_PRIMES
    ab, ac, bc = a * b, a * c, b * c
    denominator = b * c * (c - a)
    explicit = add([a], scale(multiply([-ab, 1], [-ac, 1]), Fraction(1, denominator)))
    direct = interpolate([(ab, a), (ac, a), (bc, b)])
    require(explicit == direct, 'Explicit quadratic differs from direct interpolation.')
    require((ab, ac, bc, denominator) == (667, 713, 899, 7192),
            'Fixed quadratic literals differ.')
    quadratic_evaluations = []
    for node, expected in ((667, 23), (713, 23), (899, 29)):
        actual = evaluate(explicit, node)
        require(actual == expected, 'Quadratic catalogue evaluation failed.')
        quadratic_evaluations.append({'node': node, 'known_label': expected,
                                      'evaluation': rational_record(actual), 'passed': True})
    outside = evaluate(explicit, 551)
    require(outside == Fraction(794, 31) and outside != 19,
            'Fixed outside-catalogue evaluation differs.')
    result = {
        'byline': 'Dom the Developer', 'passed': True,
        'scope': 'Fixed exact interpolation fixtures using supplied forward-generated labels. Not blind factor recovery or a solver benchmark.',
        'arithmetic': 'Python standard-library fractions.Fraction; exact reduced rational coefficients.',
        'catalogue_primes': list(CATALOGUE), 'prefix_lengths': list(range(2, 7)),
        'catalogue_node_evaluations': node_evaluations,
        'coefficient_level_recurrence_identities': len(recurrences),
        'new_node_corrections_evaluated': new_node_corrections,
        'catalogues': catalogue_records, 'nested_recurrences': recurrences,
        'quadratic': {'primes': list(QUADRATIC_PRIMES),
                      'formula': '23 + (X-667)(X-713)/7192',
                      'polynomial': polynomial_record(explicit),
                      'direct_interpolation_coefficients_match': True,
                      'catalogue_evaluations': quadratic_evaluations,
                      'outside_catalogue': {'N': 551, 'evaluation': rational_record(outside),
                                            'known_smaller_prime': 19,
                                            'equals_known_smaller_prime': False}},
        'known_catalogue_labels_used': True,
        'large_or_RSA_inputs_accessed': False,
        'blind_recovery_claimed': False,
        'novelty_or_speed_claimed': False,
        'environment': {'python': sys.version.split()[0],
                        'implementation': platform.python_implementation(),
                        'system': platform.system(), 'machine': platform.machine()},
        'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_seconds_diagnostic_before_output': perf_counter() - started,
    }
    (RESULT_DIR / 'results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'passed': True, 'catalogue_nodes_checked': node_evaluations,
                     'coefficient_recurrences_checked': len(recurrences),
                     'catalogues': [{'h': r['h'], 'nodes': r['node_count'],
                                     'degree': r['polynomial']['degree'],
                                     'max_numerator_bits': r['polynomial']['max_numerator_bits'],
                                     'max_denominator_bits': r['polynomial']['max_denominator_bits']}
                                    for r in catalogue_records],
                     'quadratic_outside_value': str(outside)}, indent=2))


if __name__ == '__main__':
    main()
