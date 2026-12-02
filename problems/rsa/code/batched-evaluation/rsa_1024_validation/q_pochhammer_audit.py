"""Deterministic algebra-only checks for q_pochhammer.py; no timings."""
from __future__ import annotations

from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random

from q_pochhammer import (
    GeometricCounts, OperationCounts, PochhammerCounts, PolynomialKernel,
    _build_block, q_pochhammer_value, streamed_pochhammer_value,
)

HERE = Path(__file__).resolve().parent
SEED = 2026120107


def direct(modulus: int, A: int, q: int, length: int) -> int:
    # Deliberately independent: each term uses pow(q,k,modulus).
    result = 1
    for k in range(length):
        result = result * (1 - A * pow(q, k, modulus)) % modulus
    return result


def naive_block(modulus: int, q: int, degree: int) -> list[int]:
    result = [1]
    power = 1
    for _ in range(degree):
        out = [0] * (len(result) + 1)
        for i, value in enumerate(result):
            out[i] = (out[i] + value) % modulus
            out[i+1] = (out[i+1] - power*value) % modulus
        result = out
        power = power * q % modulus
    return result


def main() -> None:
    rng = Random(SEED)
    count = independent_count = construction_count = rejection_count = 0
    repeated_point_cases = nonunit_A_cases = tail_cases = 0
    example_values = []
    total_kernel, total_geo, total_q = (
        OperationCounts(), GeometricCounts(), PochhammerCounts()
    )

    def check(N: int, A: int, q: int, K: int, *, independent: bool = True) -> None:
        nonlocal count, independent_count, repeated_point_cases, nonunit_A_cases, tail_cases
        got = q_pochhammer_value(N, A, q, K, stats=total_q,
                                 kernel_stats=total_kernel, geometric_stats=total_geo)
        expected = streamed_pochhammer_value(N, A, q, K)
        assert got == expected, (N, A, q, K, got, expected)
        if independent:
            assert got == direct(N, A, q, K), (N, A, q, K, "power oracle")
            independent_count += 1
        count += 1
        nonunit_A_cases += gcd(A, N) != 1
        if K:
            s = isqrt(K)
            s += s*s < K
            t, r = divmod(K, s)
            tail_cases += r != 0
            gamma = pow(q, s, N)
            points = [pow(gamma, j, N) for j in range(t)]
            repeated_point_cases += len(set(points)) < len(points)

    # Systematic empty, constant-base, zero and nonunit-argument cases.
    for N in (4, 6, 9, 15, 25, 35, 64, 143, 225, 561, 1729):
        for q in (1, N-1):
            for A in (0, 1, 2, N//3):
                for K in (0, 1, 2, 3, 7, 8, 9, 16, 17, 32, 33):
                    check(N, A, q, K)

    # General composite rings, arbitrary representatives and nonsquare lengths.
    for _ in range(180):
        N = rng.randrange(2, 1 << 20) * rng.randrange(2, 1 << 20)
        q = rng.randrange(1, N)
        while gcd(q, N) != 1:
            q = rng.randrange(1, N)
        if rng.randrange(2):
            q -= 3*N
        A = rng.randrange(-2*N, 3*N)
        K = rng.randrange(0, 4097)
        check(N, A, q, K, independent=K <= 256)

    # Audit the recursive polynomial construction independently of evaluation.
    for _ in range(120):
        N = rng.choice((8, 15, 35, 64, 143, 561, 1729, 1000036000099))
        q = rng.randrange(1, N)
        while gcd(q, N) != 1:
            q = rng.randrange(1, N)
        degree = rng.randrange(0, 67)
        block, q_degree = _build_block(PolynomialKernel(N), q, degree, None)
        assert block == naive_block(N, q, degree), (N, q, degree)
        assert q_degree == pow(q, degree, N), (N, q, degree, "power")
        construction_count += 1

    # Degree/point boundary, long tail, and the frozen benchmark inputs.
    N, A, q = 1000036000099, 5, 4
    small_primes = (1000003, 1000033)
    for prime in small_primes:
        assert prime % 5 == 3
        assert all(prime % d for d in range(2, isqrt(prime)+1))
        assert pow(A, (prime-1)//2, prime) == prime-1
    for K in (1 << 10, 1 << 14, 1 << 18, (1 << 20)-1, 1 << 20):
        check(N, A, q, K, independent=False)
        value = q_pochhammer_value(N, A, q, K)
        assert gcd(value, N) == 1
        example_values.append({"N": N, "A": A, "q": q, "K": K, "value": value})
    check(N, 1000003, 2, 12345, independent=False)
    check(1 << 40, 5, 3, 127)

    invalid = [
        (1, 1, 1, 1), ((1 << 40)+1, 1, 1, 1),
        (15, 1, 3, 1), (15, 1, 0, 0), (15, 1, 2, -1),
        (15, 1, 2, (1 << 20)+1), (15, 1, 2, True),
        (15, True, 2, 1), (15, 1, 2.0, 1), (15.0, 1, 2, 1),
    ]
    for args in invalid:
        try:
            q_pochhammer_value(*args)
        except (ValueError, TypeError):
            rejection_count += 1
        else:
            raise AssertionError((args, "invalid input accepted"))

    source_files = [HERE / "q_pochhammer.py",
                    HERE.parent / "evaluator_batch" / "batch_kernel.py",
                    HERE.parent / "evaluator_batch" / "geometric_batch.py"]
    result = {
        "author": "Dom the Developer", "status": "passed", "seed": SEED,
        "scope": "Bounded polynomial algebra only; modulus <= 2^40; K <= 2^20; no factor search.",
        "product_cases": count, "independent_modular_power_oracle_cases": independent_count,
        "independent_polynomial_construction_cases": construction_count,
        "invalid_input_rejections": rejection_count, "repeated_evaluation_point_cases": repeated_point_cases,
        "nonunit_argument_cases": nonunit_A_cases, "unit_argument_cases": count-nonunit_A_cases,
        "nonempty_tail_cases": tail_cases,
        "benchmark_input_certificate": {
            "factors": list(small_primes), "trial_primality_verified": True,
            "legendre_5_mod_each_prime": [-1, -1],
            "all_benchmark_factors_are_units": True,
            "justification": "5 is a nonresidue and 4^k is a square modulo each of the two primes."
        },
        "largest_implicit_length": 1 << 20, "benchmark_and_boundary_values": example_values,
        "operation_counts": total_kernel.to_dict(), "geometric_counts": total_geo.to_dict(),
        "pochhammer_counts": total_q.to_dict(),
        "counter_note": "Local/geometric scalar-product categories are already included in kernel modular_products; do not sum them again.",
        "source_sha256": {str(path.relative_to(HERE.parent)): sha256(path.read_bytes()).hexdigest()
                          for path in source_files},
    }
    path = HERE / "q_pochhammer_audit_results.json"
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in (
        "status", "product_cases", "independent_modular_power_oracle_cases",
        "independent_polynomial_construction_cases", "invalid_input_rejections",
        "repeated_evaluation_point_cases", "unit_argument_cases",
        "nonempty_tail_cases")}, indent=2))


if __name__ == "__main__":
    main()
