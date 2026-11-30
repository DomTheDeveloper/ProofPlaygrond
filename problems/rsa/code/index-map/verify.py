#!/usr/bin/env python3
"""Exact, finite checks for the index-map paper; Python standard library only."""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import itertools
import json
import math
import os
from pathlib import Path
import platform
import resource
import sys
import time
import tracemalloc


PARAMETERS = ((7, 3), (11, 2), (13, 2), (31, 3), (101, 2))


def is_prime(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def divisors(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def fibonacci(n: int) -> int:
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def build_index(ell: int, root: int) -> list[int]:
    """Validate a supplied primitive root and return residue -> exponent.

    Index -1 is a sentinel at residue zero, where the discrete log is undefined.
    No factor of the semiprime being profiled is an input to this function.
    """
    assert is_prime(ell)
    indices = [-1] * ell
    residue = 1
    for exponent in range(ell - 1):
        assert indices[residue] == -1, "supplied root is not primitive"
        indices[residue] = exponent
        residue = residue * root % ell
    assert residue == 1 and all(v >= 0 for v in indices[1:])
    return indices


def deep_size(value: object, seen: set[int] | None = None) -> int:
    """Reachable CPython object sizes, counting shared objects only once."""
    if seen is None:
        seen = set()
    if id(value) in seen:
        return 0
    seen.add(id(value))
    total = sys.getsizeof(value)
    if isinstance(value, dict):
        total += sum(deep_size(k, seen) + deep_size(v, seen)
                     for k, v in value.items())
    elif isinstance(value, (list, tuple)):
        total += sum(deep_size(v, seen) for v in value)
    return total


def ec_add(P, Q, a: int, prime: int):
    """Complete elementary addition over a prime field, with None as infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u and (y + v) % prime == 0:
        return None
    if P == Q:
        slope = (3 * x * x + a) * pow(2 * y, -1, prime) % prime
    else:
        slope = (v - y) * pow(u - x, -1, prime) % prime
    X = (slope * slope - x - u) % prime
    return (X, (slope * (x - X) - y) % prime)


def ec_witness() -> dict:
    N, a, b, point = 91, 2, 1, (0, 1)
    discriminant = -16 * (4 * a ** 3 + 27 * b ** 2)
    assert math.gcd(discriminant, N) == 1
    steps = []
    for multiplier in (2, 4, 8):
        x, y = point
        assert (y * y - x ** 3 - a * x - b) % N == 0
        denominator = 2 * y % N
        factor = math.gcd(denominator, N)
        record = {"target_multiplier": multiplier,
                  "input_point": list(point), "denominator": denominator,
                  "denominator_gcd": factor}
        if factor != 1:
            assert 1 < factor < N
            record["factor"] = factor
            steps.append(record)
            break
        slope = (3 * x * x + a) * pow(denominator, -1, N) % N
        X = (slope * slope - 2 * x) % N
        point = (X, (slope * (x - X) - y) % N)
        record["output_point"] = list(point)
        steps.append(record)
    assert [s.get("output_point") for s in steps] == [[1, 89], [28, 13], None]
    assert steps[-1]["factor"] == 13
    local = []
    for prime in (7, 13):
        count = 1 + sum((y * y - x ** 3 - a * x - b) % prime == 0
                        for x in range(prime) for y in range(prime))
        P = (0, 1)
        Q = None
        point_order = None
        scalar8 = None
        for k in range(1, max(count, 8) + 1):
            Q = ec_add(Q, P, a, prime)
            if Q is None and point_order is None:
                point_order = k
            if k == 8:
                scalar8 = Q
        assert point_order is not None and count % point_order == 0
        local.append({"prime": prime, "group_order": count,
                      "point_order": point_order,
                      "scalar_8_point": scalar8})
    assert [r["group_order"] for r in local] == [5, 8]
    assert [r["point_order"] for r in local] == [5, 8]
    assert local[0]["scalar_8_point"] is not None
    assert local[1]["scalar_8_point"] is None
    affine_count = sum((y * y - x ** 3 - a * x - b) % N == 0
                       for x in range(N) for y in range(N))
    projective_crt_count = math.prod(row["group_order"] for row in local)
    assert affine_count == 28 and projective_crt_count == 40
    return {"N": N, "curve_a": a, "curve_b": b,
            "initial_point": [0, 1], "discriminant": discriminant,
            "discriminant_gcd": math.gcd(discriminant, N),
            "doublings": steps, "local_checks": local,
            "affine_points_mod_N": affine_count,
            "naive_affine_points_plus_one": affine_count + 1,
            "projective_group_order_by_CRT": projective_crt_count,
            "scope": "Hand-selected arithmetic illustration; not an ECM performance benchmark."}


def cpu_model() -> str:
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or "not reported"


def json_bytes(value: object) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def run(output: Path) -> dict:
    output.mkdir(parents=True, exist_ok=True)
    started = time.perf_counter()
    phase = time.perf_counter()
    tables = {ell: build_index(ell, root) for ell, root in PARAMETERS}
    build_seconds = time.perf_counter() - phase

    phase = time.perf_counter()
    per_modulus = []
    for ell, root in PARAMETERS:
        table = tables[ell]
        orders = divisors(ell - 1)
        pair_count = character_count = 0
        for u in range(1, ell):
            for v in range(1, ell):
                n = u * v % ell
                assert (table[u] + table[v] - table[n]) % (ell - 1) == 0
                assert pow(root, table[n], ell) == n
                pair_count += 1
                for d in orders:
                    assert (table[u] + table[v] - table[n]) % d == 0
                    exponent = (ell - 1) // d
                    assert pow(n, exponent, ell) == (pow(u, exponent, ell)
                                                    * pow(v, exponent, ell)) % ell
                    character_count += 1
        per_modulus.append({"prime": ell, "primitive_root": root,
                            "orders_including_trivial": orders,
                            "unit_pair_cases": pair_count,
                            "character_cases_including_trivial": character_count,
                            "character_cases_nontrivial": character_count - pair_count})
    exhaustive_seconds = time.perf_counter() - phase

    phase = time.perf_counter()
    primes = [p for p in range(103, 4094) if is_prime(p)]
    distinct_pairs = list(itertools.islice(itertools.combinations(primes, 2), 3000))
    cases = [(PARAMETERS[i // 600][0], p, q, p * q)
             for i, (q, p) in enumerate(distinct_pairs)]
    assert len(cases) == len({n for _, _, _, n in cases}) == 3000
    cohort_setup_seconds = time.perf_counter() - phase
    phase = time.perf_counter()
    remainders = [(ell, n % ell) for ell, _, _, n in cases]
    query_setup_seconds = time.perf_counter() - phase
    phase = time.perf_counter()
    answers = [tables[ell][residue] for ell, residue in remainders]
    query_seconds = time.perf_counter() - phase
    phase = time.perf_counter()
    for (ell, p, q, N), answer in zip(cases, answers):
        assert p > q and p * q == N and math.gcd(N, ell) == 1
        assert answer == (tables[ell][p % ell] + tables[ell][q % ell]) % (ell - 1)
    cohort_verify_seconds = time.perf_counter() - phase

    phase = time.perf_counter()
    pairs31 = [(a, (10 - a) % 30) for a in range(30)]
    unordered31 = sorted({tuple(sorted(pair)) for pair in pairs31})
    unequal31 = [pair for pair in pairs31 if pair[0] != pair[1]]
    assert (len(pairs31), len(unordered31), len(unequal31)) == (30, 16, 28)
    # For each modulus and each possible product unit, construct its entire fiber.
    # The inverse parametrization is checked against the defining equation, and
    # injectivity is checked directly. Every first coordinate occurs exactly once.
    modulus_count = product_unit_count = fiber_pair_count = 0
    composite_count = composite_fiber_pair_count = 0
    for m in range(2, 201):
        units = [u for u in range(1, m) if math.gcd(u, m) == 1]
        composite = not is_prime(m)
        composite_count += composite
        modulus_count += 1
        inverses = {u: pow(u, -1, m) for u in units}
        for r in units:
            fiber = [(u, r * inverses[u] % m) for u in units]
            assert len(set(fiber)) == len(units)
            assert {u for u, _ in fiber} == set(units)
            assert all(u * v % m == r and math.gcd(v, m) == 1 for u, v in fiber)
            product_unit_count += 1
            fiber_pair_count += len(fiber)
            if composite:
                composite_fiber_pair_count += len(fiber)
    fibers_seconds = time.perf_counter() - phase

    phase = time.perf_counter()
    shift = lambda n: (n + 1) % 5
    counterexamples = {
        "cheap_shift_mod_5": {"u": 2, "v": 7, "f_u": shift(2), "f_v": shift(7),
                             "f_product": shift(2 * 7),
                             "product_of_values_mod_5": shift(2) * shift(7) % 5},
        "fibonacci": {"u": 2, "v": 3, "F_u": fibonacci(2), "F_v": fibonacci(3),
                      "F_product": fibonacci(2 * 3),
                      "product_of_values": fibonacci(2) * fibonacci(3)},
    }
    shifted = counterexamples["cheap_shift_mod_5"]
    fib = counterexamples["fibonacci"]
    assert shifted["f_product"] != shifted["product_of_values_mod_5"]
    assert fib["F_product"] != fib["product_of_values"]
    elliptic = ec_witness()
    examples_seconds = time.perf_counter() - phase

    # This separate memory pass avoids tracemalloc overhead in the timed phases.
    tracemalloc.start()
    memory_tables = {ell: build_index(ell, root) for ell, root in PARAMETERS}
    memory_remainders = [(ell, N % ell) for ell, _, _, N in cases]
    memory_answers = [memory_tables[ell][r] for ell, r in memory_remainders]
    assert memory_answers == answers
    traced_current, traced_peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()

    table_payload = [{"prime": ell, "primitive_root": root,
                      "index_by_residue": tables[ell]} for ell, root in PARAMETERS]
    table_bytes = json_bytes(table_payload)
    (output / "index-tables.json").write_bytes(table_bytes)
    csv_buffer = io.StringIO(newline="")
    writer = csv.writer(csv_buffer, lineterminator="\n")
    writer.writerow(("modulus", "larger_prime", "smaller_prime", "N", "L_N"))
    for case, answer in zip(cases, answers):
        writer.writerow((*case, answer))
    cohort_bytes = csv_buffer.getvalue().encode()
    (output / "semiprimes.csv").write_bytes(cohort_bytes)

    result = {
        "status": "all_checks_passed",
        "scope": "Fresh finite checks; not a reproduction of the draft's unprovided run, not a factoring benchmark, and not a proof by testing.",
        "environment": {"python": sys.version.split()[0], "implementation": platform.python_implementation(),
                        "os": platform.platform(), "machine": platform.machine(), "cpu_model": cpu_model(),
                        "logical_cpus_reported": os.cpu_count(), "workers_used": 1},
        "exhaustive_prime_cases": per_modulus,
        "totals": {"unit_pair_cases": sum(r["unit_pair_cases"] for r in per_modulus),
                   "character_cases_including_trivial": sum(r["character_cases_including_trivial"] for r in per_modulus),
                   "character_cases_nontrivial": sum(r["character_cases_nontrivial"] for r in per_modulus)},
        "semiprime_cohort": {"generation": "First 3000 lexicographic pairs of distinct primes in [103,4093], grouped consecutively into five blocks of 600.",
                             "count": len(cases), "unique_N": len({r[3] for r in cases}),
                             "cases_per_modulus": 600, "N_min": min(r[3] for r in cases),
                             "N_max": max(r[3] for r in cases),
                             "max_input_bits": max(r[3].bit_length() for r in cases)},
        "fiber_mod31_sum10": {"ordered_count": len(pairs31), "unordered_count": len(unordered31),
                              "unequal_ordered_count": len(unequal31), "ordered_pairs": pairs31,
                              "equal_pairs": [pair for pair in pairs31 if pair[0] == pair[1]]},
        "general_unit_fibers": {"moduli_inclusive": [2, 200], "modulus_count": modulus_count,
                                "composite_modulus_count": composite_count, "product_unit_buckets": product_unit_count,
                                "ordered_pairs_checked": fiber_pair_count,
                                "composite_ordered_pairs_checked": composite_fiber_pair_count},
        "counterexamples": counterexamples, "elliptic_curve_witness": elliptic,
        "timings_seconds": {"index_build_and_root_validation": build_seconds,
                            "exhaustive_prime_identity_verification": exhaustive_seconds,
                            "cohort_generation": cohort_setup_seconds,
                            "query_setup_remainders_3000": query_setup_seconds,
                            "online_index_lookups_3000": query_seconds,
                            "known_factor_cohort_verification": cohort_verify_seconds,
                            "general_unit_fiber_verification": fibers_seconds,
                            "counterexamples_and_elliptic_verification": examples_seconds,
                            "elapsed_before_receipt_serialization": time.perf_counter() - started},
        "memory_bytes": {"index_reachable_python_objects": deep_size(tables),
                         "separate_build_and_query_tracemalloc_current": traced_current,
                         "separate_build_and_query_tracemalloc_peak": traced_peak,
                         "process_peak_RSS": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024},
        "measurement_notes": ["Wall time uses time.perf_counter, one run; not a statistically stable microbenchmark.",
                              "Lookup timing includes Python iteration and output-list allocation; remainder reduction is timed separately.",
                              "Tables use supplied roots; validation proves each root is primitive by exhausting its cycle.",
                              "Known factors are used only to generate and verify the finite cohort, never as inputs to an N-only lookup.",
                              "tracemalloc covers a separate table-build/remainder/lookup pass; process RSS covers this entire Python process.",
                              "RSS conversion assumes Linux ru_maxrss in KiB. Reported logical CPU count may differ from the container CPU quota; no host-RAM total is inferred.",
                              "The CSV is a verification cohort, not a precomputed factor-answer index used by the lookup."],
        "cost_model": {"tuple_order": ["T_build", "T_setup", "T_online", "T_verify", "S_index", "S_peak"],
                       "parameters": "b=bit_length(N), k=bit_length(ell), t=number of requested character orders; random-access RAM with schoolbook bit-operation charges for integer arithmetic and data reads.",
                       "one_supplied_root_index": ["O(ell*k^2)", "0", "0", "included in build", "O(ell*k) packed bits", "O(ell*k) packed bits"],
                       "one_N_query_after_build": ["shared index above", "O(b*k) for N mod ell", "O(k) table read; O(t*k^2) to emit t order projections", "O(k^3) to verify g^L equals the residue", "shared index above", "index plus O(b+t*k) bits"],
                       "one_exhaustive_prime_verification": "O((ell-1)^2*tau(ell-1)*k^3) bit operations; exact field powers included.",
                       "general_modulus_bucket_check": "For each m and every r in its phi(m) units, construct phi(m) inverse-parametrized pairs; O(sum_{m<=200} phi(m)^2) pair checks, plus inversion and arithmetic costs.",
                       "ec_demo": "Three doubling attempts with b=bit_length(N); O(b^3) is a conservative schoolbook bound per gcd/inversion. Local point counts use exhaustive O(r^2) small-field point tests; the additional affine comparison scans all N^2 residue pairs, only for N=91.",
                       "first_and_amortized": "For Q inputs using fixed tables: first query includes T_build+T_setup+T_online+T_verify; average includes T_build/Q+T_setup+T_online+T_verify. Input generation and the correctness test suite are separately reported."},
        "files": {"index-tables.json": {"bytes": len(table_bytes), "sha256": hashlib.sha256(table_bytes).hexdigest()},
                  "semiprimes.csv": {"bytes": len(cohort_bytes), "sha256": hashlib.sha256(cohort_bytes).hexdigest()},
                  "verify.py": {"bytes": Path(__file__).stat().st_size,
                                "sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}},
    }
    assert result["totals"] == {"unit_pair_cases": 11180,
                                "character_cases_including_trivial": 98608,
                                "character_cases_nontrivial": 87428}
    result["files"]["checks.json"] = {"bytes": 0}
    while True:
        receipt = json_bytes(result)
        if result["files"]["checks.json"]["bytes"] == len(receipt):
            break
        result["files"]["checks.json"]["bytes"] = len(receipt)
    (output / "checks.json").write_bytes(receipt)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[2] / "artifacts" / "index-map")
    args = parser.parse_args()
    report = run(args.output)
    print(json.dumps({"status": report["status"], "totals": report["totals"],
                      "semiprime_count": report["semiprime_cohort"]["count"],
                      "unit_fibers": report["general_unit_fibers"],
                      "timings_seconds": report["timings_seconds"],
                      "memory_bytes": report["memory_bytes"],
                      "environment": report["environment"], "files": report["files"]}, indent=2))
