#!/usr/bin/env python3
"""Bounded exact verification of Round VI moment results.

Standard library only. Fixed finite supports and supplied toy distributions;
no RSA target inputs, unknown-factor reconstruction, or network activity.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import hashlib
import json
import platform
import time


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def solve(a, b):
    """Exact solution of a full-column-rank system; None if inconsistent."""
    a = [[F(x) for x in row] + [F(y)] for row, y in zip(a, b)]
    nr, nc = len(a), len(a[0]) - 1
    pivot_rows = []
    row = 0
    for col in range(nc):
        pivot = next((i for i in range(row, nr) if a[i][col]), None)
        if pivot is None:
            return None
        a[row], a[pivot] = a[pivot], a[row]
        v = a[row][col]
        a[row] = [x / v for x in a[row]]
        for i in range(nr):
            if i != row and a[i][col]:
                v = a[i][col]
                a[i] = [x - v * y for x, y in zip(a[i], a[row])]
        pivot_rows.append(row)
        row += 1
    if any(all(v == 0 for v in r[:nc]) and r[nc] for r in a):
        return None
    return [a[pivot_rows[j]][nc] for j in range(nc)]


def polynomial(nodes, values):
    return solve([[x**j for j in range(len(nodes))] for x in nodes], values)


def evaluate(coefficients, x):
    answer = F(0)
    for c in reversed(coefficients):
        answer = answer * x + c
    return answer


def barycentric(nodes):
    weights = []
    for i, x in enumerate(nodes):
        d = F(1)
        for j, y in enumerate(nodes):
            if i != j:
                d *= x - y
        weights.append(1 / d)
    return weights


def circuits(nodes, k):
    out = []
    for indices in combinations(range(len(nodes)), k + 2):
        selected = [nodes[i] for i in indices]
        w = barycentric(selected)
        for power in range(k + 1):
            assert dot(w, [x**power for x in selected]) == 0
        assert dot(w, [x ** (k + 1) for x in selected]) == 1
        out.append((indices, w, sum(map(abs, w))))
    return out


def minimax(nodes, values, k, cached=None):
    best = None
    for indices, w, norm in cached or circuits(nodes, k):
        c = dot(w, [values[i] for i in indices]) / norm
        if best is None or abs(c) > best[0]:
            best = (abs(c), indices, w, norm, c)
    error, indices, w, norm, c = best
    adjusted = [values[i] - c * (1 if wi > 0 else -1)
                for i, wi in zip(indices, w)]
    coeff = polynomial([nodes[i] for i in indices[:-1]], adjusted[:-1])
    assert coeff is not None
    assert all(abs(evaluate(coeff, x) - h) <= error
               for x, h in zip(nodes, values))
    positive = [max(wi, 0) / (norm / 2) for wi in w]
    negative = [max(-wi, 0) / (norm / 2) for wi in w]
    assert sum(positive) == sum(negative) == 1
    for power in range(k + 1):
        xp = [nodes[i]**power for i in indices]
        assert dot(positive, xp) == dot(negative, xp)
    hp = [values[i] for i in indices]
    assert abs(dot(positive, hp) - dot(negative, hp)) == 2 * error
    return error, coeff


def feasible_vertices(nodes, k, moments):
    vertices = set()
    for size in range(1, k + 2):
        for indices in combinations(range(len(nodes)), size):
            weights = solve([[nodes[i]**j for i in indices]
                             for j in range(k + 1)], moments)
            if weights is None or min(weights) < 0:
                continue
            full = [F(0)] * len(nodes)
            for i, weight in zip(indices, weights):
                full[i] = weight
            assert sum(full) == 1
            vertices.add(tuple(full))
    assert vertices
    return vertices


def dual_bounds(nodes, values, k, moments):
    lower, upper = [], []
    for indices in combinations(range(len(nodes)), k + 1):
        coeff = polynomial([nodes[i] for i in indices],
                           [values[i] for i in indices])
        residuals = [evaluate(coeff, x) - h for x, h in zip(nodes, values)]
        if min(residuals) >= 0:
            upper.append(dot(coeff, moments))
        if max(residuals) <= 0:
            lower.append(dot(coeff, moments))
    assert lower and upper
    return max(lower), min(upper)


def majority_coefficients(n):
    assert n > 0 and n % 2 == 1
    s = (n - 1) // 2
    derivative_scale = F(n * comb(2 * s, s), 2 ** (2 * s + 1))
    coeff = [F(0)] * (n + 1)
    coeff[0] = F(1, 2)
    for j in range(s + 1):
        coeff[2 * j + 1] = derivative_scale * (-1)**j * comb(s, j) / (2 * j + 1)
    return coeff


def majority_probability(n, z):
    p = (1 + z) / 2
    return sum((F(comb(n, j)) * p**j * (1 - p)**(n - j)
                for j in range((n + 1) // 2, n + 1)), F(0))


def certified_odd_degree(count, gamma):
    n = 1
    while 16 * count**2 * (1 - gamma**2)**n > 1:
        n += 2
    return n


def nearest_integer(x):
    return (x + F(1, 2)).numerator // (x + F(1, 2)).denominator


def main():
    started = time.perf_counter()
    counts = dict(minimax_cases=0, dual_circuits=0, fiber_cases=0,
                  sparse_reconstructions=0, sparse_sharpness_witnesses=0,
                  majority_point_checks=0, rounded_count_cases=0,
                  noisy_rounded_count_cases=0)
    minimax_table = []
    for m in range(2, 9):
        supports = [list(map(F, range(1, m + 1))),
                    [F((i + 1)**2) for i in range(m)],
                    [F((i + 1)**2, i + 2) for i in range(m)]]
        for nodes in supports:
            for k in range(min(3, m - 2) + 1):
                cached = circuits(nodes, k)
                counts['dual_circuits'] += len(cached)
                targets = [[F(i < cutoff) for i in range(m)]
                           for cutoff in range(1, m)]
                targets.append([F(i % 3 - 1) + F(i * i, 7) for i in range(m)])
                for target in targets:
                    minimax(nodes, target, k, cached)
                    counts['minimax_cases'] += 1
    nodes = list(map(F, range(1, 9)))
    target = [F(i < 4) for i in range(8)]
    for k in range(7):
        error, coeff = minimax(nodes, target, k)
        minimax_table.append(dict(degree=k, error=str(error), coefficients=list(map(str, coeff))))

    for m in range(3, 8):
        for nodes in [list(map(F, range(1, m + 1))),
                      [F((i + 1)**2, i + 2) for i in range(m)]]:
            distributions = [[F(1 if i == j else 0) for i in range(m)]
                             for j in (0, m - 1)]
            distributions += [[F(1, m)] * m,
                              [F(i + 1, m * (m + 1) // 2) for i in range(m)],
                              [F(i == 0 or i == m - 1, 2) for i in range(m)]]
            for k in range(3):
                for distribution in distributions:
                    moments = [dot(distribution, [x**j for x in nodes])
                               for j in range(k + 1)]
                    vertices = feasible_vertices(nodes, k, moments)
                    for cutoff in range(1, m):
                        values = [F(i < cutoff) for i in range(m)]
                        endpoints = [dot(values, vertex) for vertex in vertices]
                        primal = (min(endpoints), max(endpoints))
                        assert primal == dual_bounds(nodes, values, k, moments)
                        assert primal[0] <= dot(values, distribution) <= primal[1]
                        counts['fiber_cases'] += 1
    fiber_examples = []
    nodes = list(map(F, range(1, 9)))
    target = [F(i < 4) for i in range(8)]
    for mean in (F(1), F(9, 2), F(8)):
        vertices = feasible_vertices(nodes, 1, [F(1), mean])
        vals = [dot(target, v) for v in vertices]
        fiber_examples.append(dict(mean=str(mean), interval=[str(min(vals)), str(max(vals))]))

    for s in range(1, 7):
        for shape in range(3):
            atoms = [F(i + 1) if shape == 0 else F((i + 1)**2, shape + 1)
                     for i in range(s)]
            for weight_shape in range(3):
                numerators = [(i + 1)**weight_shape for i in range(s)]
                weights = [F(x, sum(numerators)) for x in numerators]
                moments = [dot(weights, [x**j for x in atoms]) for j in range(2 * s)]
                hankel = [[moments[i + j] for j in range(s)] for i in range(s)]
                coeff = solve(hankel, [-moments[s + i] for i in range(s)])
                assert coeff is not None
                coeff += [F(1)]
                assert all(evaluate(coeff, x) == 0 for x in atoms)
                recovered = solve([[x**j for x in atoms] for j in range(s)], moments[:s])
                assert recovered == weights
                counts['sparse_reconstructions'] += 1
    for s in range(1, 9):
        atoms = list(map(F, range(1, 2 * s + 1)))
        w = barycentric(atoms)
        total = sum(wi for wi in w if wi > 0)
        pos = [max(wi, 0) / total for wi in w]
        neg = [max(-wi, 0) / total for wi in w]
        assert sum(wi > 0 for wi in w) == sum(wi < 0 for wi in w) == s
        for j in range(2 * s - 1):
            assert dot(pos, [x**j for x in atoms]) == dot(neg, [x**j for x in atoms])
        assert dot(pos, [x**(2 * s - 1) for x in atoms]) != dot(neg, [x**(2 * s - 1) for x in atoms])
        counts['sparse_sharpness_witnesses'] += 1

    for n in (1, 3, 5, 9, 17, 33, 65):
        coeff = majority_coefficients(n)
        assert sum(map(abs, coeff)) <= 2**(n - 1)
        for numerator in range(-20, 21):
            z = F(numerator, 20)
            value = majority_probability(n, z)
            assert evaluate(coeff, z) == value
            assert 0 <= value <= 1
            assert majority_probability(n, -z) == 1 - value
            if z:
                error = abs(value - F(z > 0))
                assert error**2 <= (1 - z*z)**n
            counts['majority_point_checks'] += 1

    rounded_examples = []
    for r in range(1, 7):
        count = 2**r
        for gamma in (F(1, 3), F(1, 2), F(2, 3)):
            n = certified_odd_degree(count, gamma)
            coeff = majority_coefficients(n)
            nodes = [(1 if i >= count // 3 else -1) * (gamma + (1 - gamma) * F(i + 1, count + 1))
                     for i in range(count)]
            true_count = sum(x > 0 for x in nodes)
            moments = [sum((x**j for x in nodes), F(0)) / count for j in range(n + 1)]
            estimate = count * dot(coeff, moments)
            assert nearest_integer(estimate) == true_count
            assert abs(estimate - true_count) < F(1, 4)
            norm = sum(map(abs, coeff[1:]))
            delta = F(1, 8 * count) / max(F(1), norm)
            perturbed = [moments[0]] + [x + delta * (1 if c >= 0 else -1)
                                      for x, c in zip(moments[1:], coeff[1:])]
            noisy_estimate = count * dot(coeff, perturbed)
            assert abs(noisy_estimate - estimate) <= F(1, 8)
            assert nearest_integer(noisy_estimate) == true_count
            counts['rounded_count_cases'] += 1
            counts['noisy_rounded_count_cases'] += 1
            if r == 6:
                rounded_examples.append(dict(count=count, gamma=str(gamma), degree=n,
                                             true_count=true_count,
                                             exact_filter_minimum_degree=count - 1,
                                             max_moment_noise=str(delta)))

    # A 1024-distinct-node example with a certified half-unit margin. The
    # direct binomial sum and moment polynomial are independently evaluated.
    count, gamma, denominator = 1024, F(1, 2), 4096
    n = certified_odd_degree(count, gamma)
    coeff = majority_coefficients(n)
    numerators = [(1 if i >= count // 3 else -1) * (2048 + i + 1)
                  for i in range(count)]
    power_sums = [0] * (n + 1)
    for a in numerators:
        power = 1
        for j in range(n + 1):
            power_sums[j] += power
            power *= a
    moments = [F(total, count * denominator**j) for j, total in enumerate(power_sums)]
    estimate = count * dot(coeff, moments)
    direct_numerator = sum(comb(n, j) * (denominator + a)**j * (denominator - a)**(n - j)
                           for a in numerators for j in range((n + 1) // 2, n + 1))
    direct = F(direct_numerator, (2 * denominator)**n)
    assert estimate == direct
    true_count = sum(a > 0 for a in numerators)
    assert nearest_integer(estimate) == true_count
    assert abs(estimate - true_count) < F(1, 4)
    delta = F(1, 2**(n + 10 + 2))
    perturbed = [moments[0]] + [x + delta * (1 if c >= 0 else -1)
                              for x, c in zip(moments[1:], coeff[1:])]
    noisy_estimate = count * dot(coeff, perturbed)
    assert abs(noisy_estimate - estimate) <= F(1, 8)
    assert nearest_integer(noisy_estimate) == true_count
    counts['rounded_count_cases'] += 1
    counts['noisy_rounded_count_cases'] += 1
    rounded_examples.append(dict(count=count, gamma=str(gamma), degree=n,
                                 true_count=true_count, minimum_exact_filter_degree=count - 1,
                                 nonconstant_terms=sum(c != 0 for c in coeff[1:]),
                                 max_moment_noise=str(delta),
                                 absolute_count_error_float=float(abs(estimate - true_count)),
                                 count_error_exact=str(abs(estimate - true_count)),
                                 independent_binomial_sum_matches=True))

    output = dict(status='all exact checks passed', counts=counts,
                  minimax_example_nodes=list(range(1, 9)),
                  minimax_example_cutoff=4, minimax_table=minimax_table,
                  fixed_data_examples=fiber_examples,
                  rounded_count_examples=rounded_examples,
                  scope='Fixed supplied finite supports; arbitrary distributions for minimax; no RSA target or factor recovery.',
                  python=platform.python_version(),
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  elapsed_seconds=time.perf_counter() - started)
    Path(__file__).with_name('results.json').write_text(json.dumps(output, indent=2) + '\n')
    print(json.dumps({k: v for k, v in output.items() if k not in ('minimax_table', 'rounded_count_examples')}, indent=2))
    print('1024-node count:', json.dumps({k: v for k, v in rounded_examples[-1].items() if k != 'count_error_exact'}))


if __name__ == '__main__':
    main()
