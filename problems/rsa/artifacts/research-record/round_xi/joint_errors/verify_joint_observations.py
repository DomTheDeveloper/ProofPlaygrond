"""Exact bounded checks for abstract complementary-width observations.

All examples are supplied integer sequences and polynomial matrices.  There is
no integer-factor recovery input, target interface, network use, or key routine.
"""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json
import platform
import time


def trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def add(a, b):
    out = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    return trim(out)


def scale(a, c):
    return trim([c * x for x in a])


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def power(a, k):
    out = [1]
    for _ in range(k):
        out = mul(out, a)
    return out


def coefficient(a, j):
    return a[j] if 0 <= j < len(a) else 0


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def matvec(a, x):
    return [dot(row, x) for row in a]


def determinant(a):
    a = [[Fraction(x) for x in row] for row in a]
    det = Fraction(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            det = -det
        v = a[j][j]
        det *= v
        for i in range(j + 1, len(a)):
            ratio = a[i][j] / v
            for k in range(j, len(a)):
                a[i][k] -= ratio * a[j][k]
    return det


def inverse(a):
    n = len(a)
    a = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        v = a[j][j]
        a[j] = [x / v for x in a[j]]
        for i in range(n):
            if i == j:
                continue
            v = a[i][j]
            a[i] = [x - v * y for x, y in zip(a[i], a[j])]
    out = [row[n:] for row in a]
    assert all(x.denominator == 1 for row in out for x in row)
    return [[int(x) for x in row] for row in out]


def observations(H, r):
    B, C = [1] * H, [1] * (H + 1)
    orders = list(range(r, 2 * r))
    coeff = [(-1) ** (k - r) * comb(2 * r - 1, k) * comb(k - 1, r - 1)
             for k in orders]
    rows = [power(C, k) for k in orders]
    rows += [[0] * k + power(B, k) for k in orders]
    weights = coeff + [(-1) ** k * c for k, c in zip(orders, coeff)]
    denominators = [(H + 1) ** k for k in orders] + [H ** k for k in orders]
    minor = [[coefficient(row, j) for j in range(2 * r)] for row in rows]
    return rows, weights, denominators, minor


def main():
    started = time.perf_counter()
    counts = defaultdict(int)
    summaries = []

    for H in range(1, 17):
        for r in range(1, 7):
            rows, w, den, A = observations(H, r)
            m = 2 * r
            identity = [0]
            for weight, row in zip(w, rows):
                identity = add(identity, scale(row, weight))
            assert trim(identity) == [1]
            counts['exact_operator_identities'] += 1
            assert determinant(A) == 1
            counts['unimodular_minors'] += 1
            inv = inverse(A)
            assert inv[0] == w
            counts['integer_inverse_first_rows'] += 1
            for j in range(m):
                unit = [int(i == j) for i in range(m)]
                h = matvec(inv, unit)
                assert matvec(A, h) == unit
                assert h[0] == w[j] != 0
                # Two nonnegative finite sequences differ in just one
                # observation coordinate; their target values differ.
                f0 = [max(0, -x) for x in h]
                f1 = [a + b for a, b in zip(f0, h)]
                assert min(f0 + f1) >= 0
                z0, z1 = matvec(A, f0), matvec(A, f1)
                assert [b - a for a, b in zip(z0, z1)] == unit
                assert f1[0] - f0[0] == w[j]
                counts['nonnegative_unit_ambiguity_witnesses'] += 1
            max_den = (H + 1) ** (2 * r - 1)
            assert max(den) == max_den
            eps_low = Fraction(1, 2 * max_den + 1)
            assert all(eps_low * a < Fraction(1, 2) for a in den)
            j = den.index(max_den)
            h = matvec(inv, [int(i == j) for i in range(m)])
            f0 = [max(0, -x) for x in h]
            f1 = [a + b for a, b in zip(f0, h)]
            z0, z1 = matvec(A, f0), matvec(A, f1)
            mid = [Fraction(a + b, 2 * d) for a, b, d in zip(z0, z1, den)]
            eps_equal = Fraction(1, 2 * max_den)
            assert all(abs(mid[i] - Fraction(z0[i], den[i])) <= eps_equal
                       and abs(mid[i] - Fraction(z1[i], den[i])) <= eps_equal
                       for i in range(m))
            assert f0[0] != f1[0]
            counts['sharp_common_precision_boundaries'] += 1

            if H >= 2:
                v = [coefficient(row, 2 * r) for row in rows]
                assert min(v) > 0 and dot(w, v) == 0
                counts['all_coordinate_shared_error_modes'] += 1
            if H in [2, 8, 16] and r in [1, 2, 3]:
                lam = sum(abs(c) * d for c, d in zip(w, den))
                summaries.append({'H': H, 'r': r, 'largest_denominator': max_den,
                                  'linear_rounding_Lambda': lam,
                                  'precision_threshold_gain': str(Fraction(lam, max_den))})

    for H in [1, 2, 5]:
        for r in [1, 2, 3]:
            _, w, _, _ = observations(H, r)
            m = 2 * r
            base = [i - r for i in range(m)]
            boxes = [[[x] for x in base]]
            for j in range(m):
                box = [[x] for x in base]
                box[j] = [base[j], base[j] + 1]
                boxes.append(box)
            boxes.append([[x, x + 1] for x in base])
            for box in boxes:
                targets = {dot(w, point) for point in product(*box)}
                assert (len(targets) == 1) == all(len(x) == 1 for x in box)
                counts['independent_box_classifications'] += 1

    rows, w, den, A = observations(2, 2)
    v = [coefficient(row, 4) for row in rows]
    assert w == [3, -2, 3, 2] and v == [1, 6, 1, 3]
    center = [12, 37, 5, 15]
    assert dot(w, center) == 7
    for t in range(11):
        sequence = [7, 0, 0, 0, t]
        z = [sum(coefficient(row, j) * x for j, x in enumerate(sequence))
             for row in rows]
        assert z == [7 + t, 7 + 6 * t, t, 3 * t]
        assert dot(w, z) == 7
        assert [a - b for a, b in zip(z, center)] == [(t - 5) * x for x in v]
        counts['shared_nuisance_family_members'] += 1
        for signs in product([-1, 1], repeat=4):
            eta = [Fraction(s, 100) for s in signs]
            observed = [Fraction(a) + e for a, e in zip(center, eta)]
            error = [a - b for a, b in zip(observed, z)]
            assert error == [e - (t - 5) * x for e, x in zip(eta, v)]
            estimate = dot(w, observed)
            assert abs(estimate - 7) <= Fraction(1, 10)
            assert round(estimate) == 7
            counts['robust_joint_error_corners'] += 1

    # A large encoded nuisance range is checked algebraically and at endpoints;
    # its integer members are not enumerated.
    nuisance_radius = 2**128
    large_center = [7 + nuisance_radius, 7 + 6 * nuisance_radius,
                    nuisance_radius, 3 * nuisance_radius]
    for theta in [-nuisance_radius, 0, nuisance_radius]:
        large_z = [a + theta * x for a, x in zip(large_center, v)]
        assert min(large_z) >= 0
        assert dot(w, large_z) == 7
        counts['large_encoded_nuisance_endpoint_checks'] += 1

    report = {
        'status': 'all exact assertions passed',
        'scope': 'fixed abstract polynomial observations and supplied integer sequences',
        'counts': dict(counts),
        'ranges': {'H': [1, 16], 'r': [1, 6]},
        'example': {'H': 2, 'r': 2, 'minor': A, 'unnormalized_weights': w,
                    'shared_error_vector': v, 'center_unnormalized': center,
                    'target': 7, 'nuisance_values_checked': [0, 10],
                    'robust_residual_radius_per_coordinate': '1/100',
                    'worst_certified_target_error': '1/10',
                    'large_encoded_nuisance_radius': str(nuisance_radius),
                    'large_nuisance_family_nonnegative': True,
                    'large_range_enumerated': False},
        'precision_comparisons': summaries,
        'arithmetic': 'Python integers and exact fractions; no floating arithmetic',
        'python_version': platform.python_version(),
        'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_seconds': round(time.perf_counter() - started, 6),
        'proof_status': 'mathematical proof in companion note; not proof-assistant verification',
    }
    output = Path(__file__).with_name('joint_observation_results.json')
    output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
