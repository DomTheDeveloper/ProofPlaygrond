"""Independent finite checks for the missing-sum mathematical audit.

Counts are checked against direct unit-pair enumeration, not against the
discriminant implementation from which the formulas were derived.
"""
from __future__ import annotations

import json
from math import gcd
from pathlib import Path
from time import perf_counter


def sums(n: int, m: int) -> set[int]:
    return {(x + n * pow(x, -1, m)) % m
            for x in range(m) if gcd(x, m) == 1}


def odd_count(n: int, p: int, e: int) -> int:
    chi = 1 if pow(n, (p - 1) // 2, p) == 1 else -1
    if chi == -1:
        return p ** (e - 1) * (p - 1) // 2
    z = 1 + (p - 1) // 2 * sum(
        p ** (e - 2 * j - 1) for j in range(1, (e - 1) // 2 + 1))
    return p ** (e - 1) * (p - 3) // 2 + 2 * z


def two_count(n: int, e: int) -> int:
    if e <= 2:
        return 1
    if e == 3:
        return 1 if n % 4 == 3 else 2
    if e == 4:
        return 2
    if n % 8 in (3, 7):
        return 2 ** (e - 3)
    if n % 8 == 5:
        return 2 ** (e - 4)
    def odd_square_count(t: int) -> int:
        return 1 if t <= 2 else 2 ** (t - 3)
    return 2 * (1 + sum(odd_square_count(e - 2 * j)
                        for j in range(2, (e - 1) // 2 + 1)))


def main() -> None:
    begin = perf_counter()
    odd_checks = two_checks = predicate_checks = covariance_checks = 0
    for p in (3, 5, 7, 11, 13, 17):
        for e in range(1, 5):
            m = p ** e
            if m > 20_000:
                continue
            for n in range(1, min(m, 100)):
                if n % p == 0:
                    continue
                observed = sums(n, m)
                assert len(observed) == odd_count(n, p, e), (n, p, e)
                odd_checks += 1
    two_rows = []
    for e in range(1, 11):
        m = 2 ** e
        sq = {x * x % m for x in range(m)}
        for n in range(1, m, 2):
            observed = sums(n, m)
            assert len(observed) == two_count(n, e), (n, e)
            two_checks += 1
            if e >= 2:
                predicate = {s for s in range(0, m, 2)
                             if ((s // 2) ** 2 - n) % m in sq}
                assert observed == predicate, (n, e, observed, predicate)
                predicate_checks += 1
        two_rows.append({"exponent": e, "modulus": m,
                         "counts_for_n_1_3_5_7": [two_count(n, e)
                                                  for n in (1, 3, 5, 7)]})
    for m in range(2, 81):
        units = [x for x in range(m) if gcd(x, m) == 1]
        for n in units:
            baseline = sums(n, m)
            for c in units:
                assert sums(c * c * n % m, m) == {c * s % m for s in baseline}
                covariance_checks += 1
    record = {
        "status": "all_assertions_passed",
        "odd_prime_power_checks": odd_checks,
        "two_power_cardinality_checks": two_checks,
        "two_power_predicate_checks": predicate_checks,
        "square_scaling_covariance_checks": covariance_checks,
        "two_power_rows": two_rows,
        "elapsed_seconds": perf_counter() - begin,
        "limits": "Finite checks support the included written proofs; they are not the proofs."
    }
    target = Path(__file__).resolve().parents[2] / "artifacts/missing-sum-extraction/math-checks.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
