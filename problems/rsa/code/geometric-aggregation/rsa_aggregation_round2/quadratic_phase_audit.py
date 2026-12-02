"""Bounded audit of polynomial-phase reductions, by Dom the Developer.

This checks exact algebra only. It does not implement the imported fast
multivariate evaluation theorem and collects no performance measurements.
The fixed cases have N <= 2**20, K <= 128, and block size <= 8.
The additional phase grids have at most four axes and volume <= 4096.
No factor search, secret factor input, or unbounded solver is present.
"""
from __future__ import annotations

import hashlib
import json
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import random


def block_polynomial(n: int, q: int, s: int) -> dict[tuple[int, int], int]:
    assert 2 <= n <= 2**20 and 1 <= s <= 8
    coefficients = {(0, 0): 1}
    for i in range(s):
        next_coefficients = {}
        weight = pow(q, i*i, n)
        for (a, b), value in coefficients.items():
            next_coefficients[a, b] = (next_coefficients.get((a, b), 0) + value) % n
            next_coefficients[a+1, b+i] = (next_coefficients.get((a+1, b+i), 0) - value*weight) % n
        coefficients = next_coefficients
    return coefficients


def evaluate_bivariate(n, coefficients, x, y):
    return sum(value*pow(x, a, n)*pow(y, b, n)
               for (a, b), value in coefficients.items()) % n


def digits(value, base, length):
    out = []
    for _ in range(length):
        value, digit = divmod(value, base)
        out.append(digit)
    assert value == 0
    return tuple(out)


def digit_count(maximum, base):
    length, capacity = 0, 1
    while capacity <= maximum:
        length += 1
        capacity *= base
    return length


def lift_coefficients(coefficients, base):
    mx = digit_count(max(a for a, _ in coefficients), base)
    my = digit_count(max(b for _, b in coefficients), base)
    lifted = {digits(a, base, mx) + digits(b, base, my): value
              for (a, b), value in coefficients.items()}
    assert len(lifted) == len(coefficients)
    return lifted, mx, my


def evaluate_lifted(n, coefficients, coordinates):
    return sum(value*prod(pow(x, digit, n) for x, digit in zip(coordinates, exponents))
               for exponents, value in coefficients.items()) % n


def check_kronecker_encoding(n, q, s, coefficients):
    # X -> T and Y -> T**(s+1); the X degree never reaches the radix.
    radix = s+1
    encoded = [1]
    for i in range(s):
        exponent = 1 + radix*i
        weight = pow(q, i*i, n)
        new = encoded + [0]*exponent
        for j, value in enumerate(encoded):
            new[j+exponent] = (new[j+exponent] - weight*value) % n
        encoded = new
    expected = [0]*len(encoded)
    for (a, b), value in coefficients.items():
        expected[a+radix*b] = value
    assert encoded == expected


def phase_grid_check(n, alpha, z, lengths, diagonal, cross, linear, constant):
    """Audit the recursive box reduction using direct polynomial evaluation.

    This is deliberately not the fast multivariate evaluator. Absolute
    coordinate offsets avoid altering the original quadratic coefficients.
    """
    dimension = len(lengths)
    volume = prod(lengths)
    assert 1 <= dimension <= 4 and volume <= 4096 and max(lengths) <= 8
    assert 2 <= n <= 2**20 and gcd(alpha, n) == 1
    counts = {'nodes': 0, 'blocks': 0, 'tail_nodes': 0, 'max_depth': 0}

    def phase(x):
        return (constant + sum(linear[i]*x[i]+diagonal[i]*x[i]*x[i]
                               for i in range(dimension))
                + sum(coefficient*x[i]*x[j] for (i, j), coefficient in cross.items()))

    def reduce_box(shape, offsets, depth):
        size = prod(shape)
        counts['nodes'] += 1
        counts['max_depth'] = max(counts['max_depth'], depth)
        if size == 0:
            return 1
        axis = max(range(dimension), key=lambda index: shape[index])
        s = max(1, isqrt(isqrt(size)))
        assert s <= shape[axis] and s <= 8
        full, tail = divmod(shape[axis], s)
        polynomial = block_polynomial(n, pow(alpha, diagonal[axis], n), s)
        others = [i for i in range(dimension) if i != axis]
        value = 1
        for other_indices in product(*(range(shape[i]) for i in others)):
            x = list(offsets)
            for index, coordinate in zip(others, other_indices):
                x[index] += coordinate
            for j in range(full):
                x[axis] = offsets[axis]+s*j
                slope = linear[axis] + 2*diagonal[axis]*x[axis]
                for (left, right), coefficient in cross.items():
                    if left == axis:
                        slope += coefficient*x[right]
                    elif right == axis:
                        slope += coefficient*x[left]
                xx = z*pow(alpha, phase(x), n) % n
                yy = pow(alpha, slope, n)
                value = value*evaluate_bivariate(n, polynomial, xx, yy) % n
                counts['blocks'] += 1
        if tail:
            next_shape, next_offsets = list(shape), list(offsets)
            next_shape[axis] = tail
            next_offsets[axis] += full*s
            assert prod(next_shape)*2 < size
            counts['tail_nodes'] += 1
            value = value*reduce_box(tuple(next_shape), tuple(next_offsets), depth+1) % n
        return value

    result = reduce_box(tuple(lengths), (0,)*dimension, 0)
    oracle = prod((1-z*pow(alpha, phase(x), n)) % n
                  for x in product(*(range(length) for length in lengths))) % n
    assert result == oracle
    return counts


def main():
    rng = random.Random(20261202)
    cases = []
    for n in (2, 4, 6, 8, 9, 15, 16, 25, 27, 35, 77, 143, 221, 1009):
        for k in (0, 1, 2, 3, 7, 16, 31, 64, 127, 128):
            for s in (1, 2, 3, 4, 5, 8):
                cases.append((n, rng.randrange(-n, 2*n), rng.randrange(-n, 2*n), k, s))
    for _ in range(300):
        n = rng.randrange(2, 2**20+1)
        cases.append((n, rng.randrange(-2*n, 2*n), rng.randrange(-2*n, 2*n),
                      rng.randrange(129), rng.randrange(1, 9)))
    totals = dict(product_cases=0, block_evaluations=0,
                  kronecker_coefficient_checks=0, digit_lift_checks=0,
                  homogeneous_decomposition_checks=0, nonempty_tails=0,
                  max_block_support=0, max_digit_variables=0,
                  max_homogeneous_components=0)
    examples = []
    for n, z, q, k, s in cases:
        polynomial = block_polynomial(n, q, s)
        check_kronecker_encoding(n, q, s, polynomial)
        totals['kronecker_coefficient_checks'] += 1
        totals['max_block_support'] = max(totals['max_block_support'], len(polynomial))
        full, tail = divmod(k, s)
        blocked = 1
        base = rng.randrange(2, 6)
        lifted, mx, my = lift_coefficients(polynomial, base)
        homogeneous = {}
        for powers, value in lifted.items():
            homogeneous.setdefault(sum(powers), {})[powers] = value
        totals['max_digit_variables'] = max(totals['max_digit_variables'], mx+my)
        totals['max_homogeneous_components'] = max(totals['max_homogeneous_components'], len(homogeneous))
        for j in range(full):
            x = z*pow(q, s*s*j*j, n) % n
            y = pow(q, 2*s*j, n)
            value = evaluate_bivariate(n, polynomial, x, y)
            oracle = prod((1-z*pow(q, (j*s+i)**2, n)) % n for i in range(s)) % n
            assert value == oracle
            coordinates = [pow(x, base**ell, n) for ell in range(mx)]
            coordinates += [pow(y, base**ell, n) for ell in range(my)]
            assert evaluate_lifted(n, lifted, coordinates) == value
            assert sum(evaluate_lifted(n, part, coordinates) for part in homogeneous.values()) % n == value
            totals['block_evaluations'] += 1
            totals['digit_lift_checks'] += 1
            totals['homogeneous_decomposition_checks'] += 1
            blocked = blocked*value % n
        for ell in range(full*s, k):
            blocked = blocked*(1-z*pow(q, ell*ell, n)) % n
        direct = prod((1-z*pow(q, ell*ell, n)) % n for ell in range(k)) % n
        assert blocked == direct
        totals['product_cases'] += 1
        totals['nonempty_tails'] += bool(tail)
        if n == 1009 and k == 127 and s in (3, 5, 8):
            examples.append(dict(N=n, z=z, q=q, K=k, block_size=s,
                                 full_blocks=full, tail=tail, result=direct,
                                 digit_base=base, variables=mx+my,
                                 explicit_block_coefficients=len(polynomial)))
    grid_counts = {'cases': 0, 'recursive_nodes': 0, 'block_evaluations': 0,
                   'tail_nodes': 0, 'maximum_depth': 0, 'maximum_volume': 0,
                   'dimensions': {str(d): 0 for d in range(1, 5)}}
    shapes = [(7, 5, 3), (8, 8, 8), (5, 5, 5, 5), (7, 7, 7, 7)]
    shapes += [tuple(rng.randrange(9) for _ in range(rng.randrange(1, 5)))
               for _ in range(300)]
    for shape in shapes:
        dimension = len(shape)
        n = rng.choice((8, 9, 15, 25, 27, 35, 77, 143, 221, 1009))
        alpha = rng.randrange(1, n)
        while gcd(alpha, n) != 1:
            alpha = rng.randrange(1, n)
        z = rng.randrange(-n, 2*n)
        diagonal = [rng.randrange(-5, 6) for _ in shape]
        cross = {(i, j): rng.randrange(-5, 6) for i in range(dimension) for j in range(i+1, dimension)}
        linear = [rng.randrange(-5, 6) for _ in shape]
        counts = phase_grid_check(n, alpha, z, shape, diagonal, cross, linear, rng.randrange(-9, 10))
        grid_counts['cases'] += 1
        grid_counts['dimensions'][str(dimension)] += 1
        grid_counts['recursive_nodes'] += counts['nodes']
        grid_counts['block_evaluations'] += counts['blocks']
        grid_counts['tail_nodes'] += counts['tail_nodes']
        grid_counts['maximum_depth'] = max(grid_counts['maximum_depth'], counts['max_depth'])
        grid_counts['maximum_volume'] = max(grid_counts['maximum_volume'], prod(shape))
    path = Path(__file__).resolve()
    report = {
        'author': 'Dom the Developer', 'date': '2026-12-02',
        'scope': 'Exact reduction audit only; no imported fast multivariate evaluator, timings, or factor recovery.',
        'all_passed': True, 'caps': {'N': 2**20, 'K': 128, 'block_size': 8,
                                    'grid_dimensions': 4, 'grid_volume': 4096},
        'counts': totals, 'quadratic_grid_reduction': grid_counts, 'examples': examples,
        'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
    }
    path.with_name('quadratic_phase_audit_results.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
