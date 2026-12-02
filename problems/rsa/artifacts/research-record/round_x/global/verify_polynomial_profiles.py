"""Bounded, supplied-data checks for the Round X polynomial-profile note.

This file contains no factoring routine, unknown-factor search, key recovery,
network input, or command-line target. All numerical examples are fixed here.
The large example is a square constructed from public parameters d and K.
"""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import comb, factorial, isqrt
from pathlib import Path
import json
import platform
import time


def difference_coefficients(values):
    values = list(values)
    out = []
    while values:
        out.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return out


def forward_difference(values):
    return difference_coefficients(values)[-1]


def polynomial_profile(d, T, j):
    return sum(T ** (d - r) * j**r for r in range(d + 1))


def compressed_sum(f, degree, length):
    coefficients = difference_coefficients(f(j) for j in range(degree + 1))
    return sum(c * comb(length, j + 1) for j, c in enumerate(coefficients))


def bivariate_newton_coefficients(f, degree):
    # First difference in the first variable, then in the second variable.
    first = [difference_coefficients(f(r, t) for r in range(degree + 1))
             for t in range(degree + 1)]
    return [difference_coefficients(first[t][i] for t in range(degree + 1))
            for i in range(degree + 1)]


def compressed_interval_sum(f, degree, period, width):
    coefficients = bivariate_newton_coefficients(f, degree)
    q, s = divmod(width, period)
    return sum(
        coefficients[i][j]
        * (comb(period, i + 1) * comb(q, j + 1)
           + comb(s, i + 1) * comb(q, j))
        for i in range(degree + 1)
        for j in range(degree + 1)
    )


def poly_add(a, b):
    out = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_scale(a, k):
    return [k * x for x in a]


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def certify_constructed_family(d, K):
    T = K ** (d + 1) + K + 1
    N = T ** (2 * d)
    L = T ** (d - 1)
    x = [L * T, -L]
    p = [T ** (d - r) for r in range(d + 1)]
    lower = poly_add([N], poly_scale(poly_mul(x, p), -1))
    upper = poly_add(poly_mul(x, poly_add(p, [1])), [-N - 1])
    lower_certificate = [0] * (d + 1) + [L]
    # F1 = L-1 + L(K-j)(1 + sum_(s=0)^d K^(d-s)j^s).
    positive_polynomial = poly_add([1], [K ** (d - s) for s in range(d + 1)])
    upper_certificate = poly_add(
        [L - 1], poly_scale(poly_mul([K, -1], positive_polynomial), L)
    )
    assert lower == lower_certificate
    assert upper == upper_certificate
    assert L >= 1 and all(c >= 0 for c in positive_polynomial)
    assert 2 * K <= T
    # These exact coefficient identities and nonnegative factors certify
    # every real j in [0,K]; they do not enumerate that interval.
    return T, N, L


def check_endpoint_cover(intervals, target):
    masses = defaultdict(int)
    for a, b, weight in intervals:
        masses[a] += weight
        masses[b + 1] -= weight
    a, b = target
    masses[a] -= 1
    masses[b + 1] += 1
    return all(value == 0 for value in masses.values())


def main():
    started = time.perf_counter()
    counts = defaultdict(int)

    for N in [17, 31, 64, 100, 257, 1024]:
        for x in range(1, 13):
            for h in range(1, 5):
                for m in range(1, 6):
                    left = forward_difference(Fraction(N, x + j * h)
                                              for j in range(m + 1))
                    product = 1
                    for j in range(m + 1):
                        product *= x + j * h
                    right = Fraction((-1)**m * factorial(m) * N * h**m,
                                     product)
                    assert left == right
                    counts['reciprocal_difference_identities'] += 1

    # Integer-square-root bounds describe the central half-band exactly:
    # 4*x*x >= N and x*x <= N. This is an intentionally small fixed grid.
    for N in range(4, 401):
        high = isqrt(N)
        low = 1
        while 4 * low * low < N:
            low += 1
        for d in range(1, 4):
            for x in range(low, high + 1):
                for h in range(1, 1 + (high - x) // (d + 1)):
                    values = [N // (x + j * h) for j in range(d + 2)]
                    counts['central_sample_grids_examined'] += 1
                    if forward_difference(values) == 0:
                        # The floor values interpolate a degree-at-most-d
                        # polynomial exactly iff this last difference is 0.
                        product = 1
                        for j in range(d + 2):
                            product *= x + j * h
                        assert factorial(d + 1) * N * h**(d + 1) < 2**d * product
                        # Squaring avoids irrational powers of N.
                        assert factorial(d + 1)**2 * h**(2 * (d + 1)) < 2**(2*d) * N**d
                        counts['central_polynomial_sample_implications'] += 1

    weights = [
        ('one', 0, lambda x, y: 1),
        ('x', 1, lambda x, y: x),
        ('y', 1, lambda x, y: y),
        ('xy', 2, lambda x, y: x * y),
        ('y2', 2, lambda x, y: y * y),
        ('x2_plus_y2', 2, lambda x, y: x * x + y * y),
    ]
    for d in range(1, 7):
        for K in range(1, 21):
            T, N, L = certify_constructed_family(d, K)
            counts['coefficient_certified_families'] += 1
            for j in range(K + 1):
                x = L * (T - j)
                y = polynomial_profile(d, T, j)
                assert N // x == y
                assert N - x * y == L * j**(d + 1)
                assert x * (y + 1) - N - 1 >= 0
                assert 4 * x * x >= N and x * x <= N
                counts['literal_constructed_floor_checks'] += 1
            span = K * L
            assert span**(2 * (d + 1)) <= N**d
            assert 9 * span**(2 * (d + 1)) >= N**d
            counts['sharp_exponent_brackets'] += 1
            for _, weight_degree, weight in weights:
                f = lambda j: weight(L * (T - j), polynomial_profile(d, T, j))
                compact = compressed_sum(f, d * weight_degree, K + 1)
                literal = sum(weight(L * (T - j), N // (L * (T - j)))
                              for j in range(K + 1))
                assert compact == literal
                counts['univariate_aggregates'] += 1

    # Independent bivariate-polynomial aggregation checks. These examples
    # test the rectangle-plus-tail summation identity, not a floor promise.
    for period in range(1, 9):
        for width in range(period, 9 * period + 1):
            for degree, f in [
                (0, lambda r, t: 3),
                (1, lambda r, t: 2 + r - 3 * t + 2 * r * t),
                (2, lambda r, t: r*r + 3*t*t + r*r*t*t - r*t),
                (3, lambda r, t: r**3 - 2*t**3 + r**2*t**3),
            ]:
                compact = compressed_interval_sum(f, degree, period, width)
                literal = sum(f(x % period, x // period) for x in range(width))
                assert compact == literal
                counts['bivariate_rectangle_tail_aggregates'] += 1

    intervals = [(1, 5, 1), (4, 8, 1), (4, 5, -1)]
    assert check_endpoint_cover(intervals, (1, 8))
    assert not check_endpoint_cover(intervals[:-1], (1, 8))
    assert not check_endpoint_cover([(1, 3, 2), (5, 8, 1)], (1, 8))
    for x in range(-2, 12):
        assert sum(w for a, b, w in intervals if a <= x <= b) == int(1 <= x <= 8)
        counts['signed_pointwise_cover_checks'] += 1
    for power in range(6):
        assert sum(w * sum(x**power for x in range(a, b + 1))
                   for a, b, w in intervals) == sum(x**power for x in range(1, 9))
        counts['signed_weighted_cover_checks'] += 1

    # A supplied square with 2^32+1 represented points. Construction and
    # certificate verification are algebraic; literal enumeration is absent.
    d, K = 3, 2**32
    T, N, L = certify_constructed_family(d, K)
    large = {
        'degree': d,
        'K': K,
        'represented_point_count': K + 1,
        'N_bit_length': N.bit_length(),
        'N_is_constructed_square': True,
        'period_bit_length': L.bit_length(),
        'certificate_checked_by_exact_polynomial_coefficients': True,
        'enumerated_large_domain': False,
        'weighted_sums': {},
    }
    for name, weight_degree, weight in weights:
        f = lambda j: weight(L * (T - j), polynomial_profile(d, T, j))
        result = compressed_sum(f, d * weight_degree, K + 1)
        large['weighted_sums'][name] = {
            'degree_bound': d * weight_degree,
            'polynomial_evaluations': d * weight_degree + 1,
            'result_bit_length': abs(result).bit_length(),
            'result_sha256': sha256(str(result).encode()).hexdigest(),
        }
        counts['large_constructed_compressed_aggregates'] += 1
    # One large aggregate has a distinct closed-form check: sum x_j.
    direct_x_formula = L * ((K + 1) * T - K * (K + 1) // 2)
    assert compressed_sum(lambda j: L * (T - j), 1, K + 1) == direct_x_formula
    counts['large_independent_closed_form_checks'] += 1

    report = {
        'status': 'all assertions passed',
        'scope': 'fixed supplied lattice/progression examples; no unknown-factor solver',
        'checks': dict(counts),
        'large_constructed_example': large,
        'python_version': platform.python_version(),
        'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_seconds': round(time.perf_counter() - started, 6),
        'proof_status': 'proofs supplied in conversation; companion note unavailable; not proof-assistant verification',
    }
    output = Path(__file__).with_name('polynomial_profile_results.json')
    output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
