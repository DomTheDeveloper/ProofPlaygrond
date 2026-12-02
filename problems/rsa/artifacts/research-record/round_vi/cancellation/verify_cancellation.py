#!/usr/bin/env python3
"""Fixed bounded exact checks of the Round VI cancellation theorems.

No user arguments and no unknown-factor target are accepted. Reference tuple
counts are computed by elementary Dirichlet convolution, independently from
the orbit formulas. Large integer examples illustrate the derived evaluator;
they are explicitly not independent full tuple-count validations.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import json
import platform
import time


def root(n, k):
    assert n >= 0 and k >= 1
    if n <= 1 or k == 1:
        return n
    if k >= n.bit_length():
        return 1
    low, high = 0, 1 << ((n.bit_length() + k - 1) // k)
    while low + 1 < high:
        mid = (low + high) // 2
        if mid ** k <= n:
            low = mid
        else:
            high = mid
    return low if high ** k > n else high


def prime_divisors(n):
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            out.append((p, a))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out


def mobius(n):
    parts = prime_divisors(n)
    if any(a > 1 for _, a in parts):
        return 0
    return (-1) ** len(parts)


def divisors(n):
    return [k for k in range(1, n + 1) if n % k == 0]


def tuple_tables(rmax, nmax):
    # d_0(1)=1, d_r(t)=sum_{x|t} d_{r-1}(t/x).
    exact = [[0] * (nmax + 1) for _ in range(rmax + 1)]
    exact[0][1] = 1
    counts = [[0] * (nmax + 1) for _ in range(rmax + 1)]
    for r in range(1, rmax + 1):
        previous, current = exact[r - 1], exact[r]
        for x in range(1, nmax + 1):
            for y in range(1, nmax // x + 1):
                current[x * y] += previous[y]
        for n in range(1, nmax + 1):
            counts[r][n] = counts[r][n - 1] + current[n]
    return exact, counts


def enumerate_tuples(r, n):
    if r == 0:
        if n >= 1:
            yield ()
        return
    for x in range(1, n + 1):
        for tail in enumerate_tuples(r - 1, n // x):
            yield (x,) + tail


def least_period(xs):
    r = len(xs)
    for t in divisors(r):
        if all(xs[j] == xs[j % t] for j in range(r)):
            return t
    raise AssertionError("No period found")


def d_mod4(n):
    h = isqrt(n)
    total = 0
    for x in range(1, h + 1):
        total = (total + n // x) % 2
    return (2 * total - h * h) % 4, h


def main():
    start = time.perf_counter()
    cases = Counter()
    failures = []

    def check(kind, condition, witness=None):
        cases[kind] += 1
        if not condition:
            failures.append({"kind": kind, "witness": witness})
            raise AssertionError((kind, witness))

    rmax, nmax = 96, 512
    exact, counts = tuple_tables(rmax, nmax)

    for r in range(1, rmax + 1):
        for ell, a in prime_divisors(r):
            for b in range(1, a + 1):
                k, modulus = ell ** (a - b + 1), ell ** b
                for n in range(nmax + 1):
                    t = root(n, k)
                    check("prime_adic_count_compression",
                          (counts[r][n] - counts[r // k][t]) % modulus == 0,
                          (r, ell, b, n))
                    if n:
                        expected = exact[r // k][t] if t ** k == n else 0
                        check("pointwise_perfect_power_support",
                              (exact[r][n] - expected) % modulus == 0,
                              (r, ell, b, n))

    primitive = {}
    for r in range(1, 33):
        ds = divisors(r)
        for n in range(nmax + 1):
            p = sum(mobius(k) * counts[r // k][root(n, k)] for k in ds)
            primitive[r, n] = p
            check("primitive_nonnegative_divisible", p >= 0 and p % r == 0,
                  (r, n, p))
            expected = sum(primitive[t, root(n, r // t)] for t in ds)
            check("exact_period_reconstruction", expected == counts[r][n],
                  (r, n))

    direct_tuple_total = 0
    for r in range(1, 7):
        for n in range(13):
            xs = list(enumerate_tuples(r, n))
            direct_tuple_total += len(xs)
            check("literal_tuple_reference", len(xs) == counts[r][n], (r, n))
            p = sum(least_period(x) == r for x in xs)
            check("literal_primitive_orbits", p == primitive[r, n], (r, n))

    weighted_tuples = 0
    for r, ell, a in [(2, 2, 1), (3, 3, 1), (4, 2, 2), (6, 2, 1), (6, 3, 1)]:
        for b in range(1, a + 1):
            k = ell ** (a - b + 1)
            for n in range(13):
                xs = list(enumerate_tuples(r, n))
                ys = list(enumerate_tuples(r // k, root(n, k)))
                for weight in [lambda z: sum(z),
                               lambda z: sum(v * v for v in z),
                               lambda z: sum(z[i] * z[(i + 1) % len(z)]
                                             for i in range(len(z))),
                               lambda z: (sum(z) % 3 == 1) - 2 * (max(z) % 2)]:
                    left = sum(weight(x) for x in xs)
                    right = sum(weight(y * k) for y in ys)
                    check("weighted_contraction", (left - right) % (ell ** b) == 0,
                          (r, ell, b, n))
                    weighted_tuples += len(xs)

    for n in range(8193):
        for k in range(1, 13):
            t = root(n, k)
            check("integer_root_certificates", t ** k <= n < (t + 1) ** k,
                  (n, k))
        for a in range(1, 7):
            k = 2 ** (a - 1)
            check("integer_root_composition",
                  isqrt(root(n, k)) == root(n, 2 * k), (n, k))
            if n <= nmax:
                value, divisions = d_mod4(root(n, k))
                check("fractional_root_mod4_evaluator", value == counts[2 ** a][n] % 4,
                      (n, a))
                check("exact_evaluator_division_count", divisions == root(n, 2 ** a),
                      (n, a))

    for n in range(1, 4097):
        h = isqrt(n)
        observed = len({n // x for x in range(1, n + 1)})
        predicted = 2 * h - (n < h * (h + 1))
        check("exact_quotient_partition_size", observed == predicted, n)

    illustrative = []
    constructed_n = (1 << 256) + 12345
    for a in range(4, 10):
        t0 = time.perf_counter()
        k = 2 ** (a - 1)
        reduced = root(constructed_n, k)
        value, divisions = d_mod4(reduced)
        illustrative.append({
            "r": 2 ** a, "input": str(constructed_n),
            "input_bits": constructed_n.bit_length(), "root_exponent": k,
            "reduced_argument": str(reduced), "floor_divisions": divisions,
            "C_r_mod4_by_proved_identity": value,
            "seconds": time.perf_counter() - t0,
            "independent_full_tuple_validation": False})

    report = {
        "title": "Round VI prime-adic cancellation checks",
        "scope": "Fixed bounded mathematical counts; no unknown-factor recovery.",
        "python": platform.python_version(),
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "reference_dimensions": [1, rmax], "reference_argument_range": [0, nmax],
        "case_counts": dict(cases), "total_case_instances": sum(cases.values()),
        "failure_count": len(failures), "failures": failures,
        "literal_tuples_enumerated": direct_tuple_total,
        "weighted_tuple_evaluations": weighted_tuples,
        "maximum_reference_count_bits": max(x.bit_length() for row in counts for x in row),
        "modulus_lifting_counterexample": {"r": 4, "n": 4, "C_r": counts[4][4],
                                            "C_r_mod4": counts[4][4] % 4,
                                            "fourth_root_mod4": root(4, 4) % 4},
        "illustrative_large_integer_evaluations": illustrative,
        "elapsed_seconds": time.perf_counter() - start,
        "limitations": [
            "Finite exact checks supplement the proofs, rather than proving theorems.",
            "Large examples evaluate the proved compressed formula only.",
            "Fractional-root work counts concern C_r modulo 4, not factorization.",
            "The quotient partition bound is representation-specific."]}
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"cases": report["total_case_instances"],
                      "failures": len(failures), "case_counts": dict(cases),
                      "elapsed_seconds": report["elapsed_seconds"],
                      "large_example_floor_divisions": [x["floor_divisions"] for x in illustrative]}, indent=2))


if __name__ == "__main__":
    main()
