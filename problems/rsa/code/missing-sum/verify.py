#!/usr/bin/env python3
"""Finite checks and a budgeted, public-input sum sieve for The Missing Sum.

Standard-library only.  The mathematical arguments in the paper, rather than
these finite checks, establish the theorems.  No factor labels enter the solver.
Run from any directory; the default output is ../../artifacts/missing-sum.
"""

from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import json
from math import gcd, isqrt, lcm
import os
from pathlib import Path
import platform
import random
import resource
import sys
from time import perf_counter
from typing import Any


SEED = 20261130
DEFAULT_BUDGET = 5000
BIT_SIZES = (20, 24, 28, 32, 36, 40)
BASE_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)


def is_prime(n: int) -> bool:
    """Exact trial division, used only for small test data and test moduli."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def next_prime(n: int) -> int:
    n = max(2, n)
    while not is_prime(n):
        n += 1
    return n


def ceil_sqrt(n: int) -> int:
    r = isqrt(n)
    return r + (r * r != n)


def decode_sum(n: int, s: int) -> tuple[int, int] | None:
    """Return descending proper factors, or None if this sum is not valid."""
    d2 = s * s - 4 * n
    if n < 2 or d2 < 0:
        return None
    d = isqrt(d2)
    if d * d != d2 or (s + d) % 2:
        return None
    p, q = (s + d) // 2, (s - d) // 2
    return (p, q) if p > q > 1 and p * q == n else None


def decode_phi(n: int, phi: int) -> tuple[int, int] | None:
    return decode_sum(n, n + 1 - phi)


def decode_sigma(n: int, sigma: int) -> tuple[int, int] | None:
    return decode_sum(n, sigma - n - 1)


def decode_lambda(n: int, lam: int) -> tuple[int, int] | None:
    """For two distinct primes: phi(N)=lambda(N)*gcd(N-1,lambda(N))."""
    if lam <= 0:
        return None
    return decode_phi(n, lam * gcd(n - 1, lam))


def power_sum_from_sum(n: int, s: int, k: int) -> int:
    if k < 0:
        raise ValueError("k must be nonnegative")
    if k == 0:
        return 2
    previous, current = 2, s
    for _ in range(2, k + 1):
        previous, current = current, s * current - n * previous
    return current


def decode_power_sum(n: int, value: int, k: int) -> tuple[int, int] | None:
    """Exact inversion for k>=1; work includes the O(k*b)-bit output size."""
    if n < 2 or k < 1:
        raise ValueError("n>=2 and k>=1 are required")
    lo, hi = ceil_sqrt(4 * n), n + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if power_sum_from_sum(n, mid, k) < value:
            lo = mid + 1
        else:
            hi = mid
    if power_sum_from_sum(n, lo, k) != value:
        return None
    return decode_sum(n, lo)


def unit_fibers(m: int) -> dict[int, set[int]]:
    """Map each unit product to all possible sums of two units modulo m."""
    units = [a for a in range(m) if gcd(a, m) == 1]
    fibers = {r: set() for r in units}
    for a in units:
        for b in units:
            fibers[a * b % m].add((a + b) % m)
    return fibers


def finite_checks() -> dict[str, Any]:
    primes = [p for p in range(3, 252) if is_prime(p)]
    pairs = 0
    for i, p in enumerate(primes):
        for q in primes[:i]:
            n, s = p * q, p + q
            phi, sigma, lam = (p - 1) * (q - 1), (p + 1) * (q + 1), lcm(p - 1, q - 1)
            expected = (p, q)
            assert decode_sum(n, s) == expected
            assert decode_phi(n, phi) == expected
            assert decode_sigma(n, sigma) == expected
            assert lam * gcd(n - 1, lam) == phi
            assert decode_lambda(n, lam) == expected
            for k in range(9):
                assert power_sum_from_sum(n, s, k) == p**k + q**k
                if k:
                    assert decode_power_sum(n, p**k + q**k, k) == expected
            pairs += 1
    # Malformed hints must not produce an unverified answer.
    assert decode_sum(77, 19) is None
    assert decode_lambda(77, 0) is None
    assert decode_power_sum(77, 122, 2) is None

    deterministic_moduli, unit_classes, ordered_unit_pairs = [], 0, 0
    for m in range(1, 129):
        fibers = unit_fibers(m)
        deterministic = all(len(sums) == 1 for sums in fibers.values())
        assert deterministic == (4 % m == 0)
        if deterministic:
            deterministic_moduli.append(m)
        unit_classes += len(fibers)
        ordered_unit_pairs += len(fibers) ** 2

    odd_primes = [ell for ell in range(3, 128) if is_prime(ell)]
    prime_classes = 0
    for ell in odd_primes:
        squares = {a * a % ell for a in range(ell)}
        for r, sums in unit_fibers(ell).items():
            chi = 1 if pow(r, (ell - 1) // 2, ell) == 1 else -1
            discriminant_sums = {s for s in range(ell) if (s * s - 4 * r) % ell in squares}
            assert sums == discriminant_sums
            assert len(sums) == (ell + chi) // 2
            prime_classes += 1

    supplied_witnesses = []
    for m, r, claimed in ((5, 2, (2, 3)), (7, 4, (2, 5)), (11, 1, (4, 7))):
        actual = unit_fibers(m)[r]
        assert set(claimed) <= actual
        supplied_witnesses.append({"modulus": m, "product": r, "claimed_sums": claimed,
                                   "complete_sum_fiber": sorted(actual), "valid": True})

    # The draft's root-count argument fails even for its selected w != +/-1.
    roots = [t for t in range(8) if gcd(t, 8) == 1 and (t * t - 4 * t + 3) % 8 == 0]
    assert roots == [1, 3, 5, 7]
    assert unit_fibers(8)[3] == {4}
    exceptional_modulus_counterexamples = []
    for m in (3, 6):
        assert 91 % m == 55 % m and 20 % m != 16 % m
        exceptional_modulus_counterexamples.append({"modulus": m, "first_primes": [13, 7],
                                                    "second_primes": [11, 5],
                                                    "product_residue": 1,
                                                    "sum_residues": [20 % m, 16 % m]})

    return {
        "all_assertions_passed": True,
        "prime_bound": 251,
        "odd_primes_in_decoder_check": len(primes),
        "distinct_prime_pairs": pairs,
        "sum_phi_sigma_lambda_decodes": 4 * pairs,
        "lambda_identity_checks": pairs,
        "newton_recurrence_checks_k_0_through_8": 9 * pairs,
        "power_sum_decodes_k_1_through_8": 8 * pairs,
        "unit_fiber_moduli_checked": 128,
        "unit_product_classes_checked": unit_classes,
        "ordered_unit_pairs_enumerated": ordered_unit_pairs,
        "universally_deterministic_moduli_through_128": deterministic_moduli,
        "odd_prime_moduli_checked": len(odd_primes),
        "prime_nonzero_product_classes_checked": prime_classes,
        "supplied_witnesses": supplied_witnesses,
        "composite_ring_counterexample": {"modulus": 8, "polynomial": "t^2-4t+3",
                                          "unit_roots": roots, "product_w": 3, "constant_sum": 4},
        "moduli_3_and_6_counterexamples": exceptional_modulus_counterexamples,
        "interpretation": "Finite regression checks; the proofs in the paper establish the general results."
    }


@dataclass(frozen=True, slots=True)
class ResidueIndex:
    moduli: tuple[int, ...]
    square_masks: tuple[bytes, ...]

    @classmethod
    def build(cls, moduli: tuple[int, ...]) -> "ResidueIndex":
        if any(ell < 3 or not is_prime(ell) for ell in moduli) or len(set(moduli)) != len(moduli):
            raise ValueError("The base must consist of distinct odd primes")
        masks = []
        for ell in moduli:
            mask = bytearray(ell)
            for a in range(ell):
                mask[a * a % ell] = 1
            masks.append(bytes(mask))
        return cls(moduli, tuple(masks))

    def payload_bytes(self) -> int:
        return sum(map(len, self.square_masks))

    def retained_python_bytes(self) -> int:
        # Includes referenced integers even when CPython interns them; a documented upper count.
        return (sys.getsizeof(self) + sys.getsizeof(self.moduli) + sum(map(sys.getsizeof, self.moduli))
                + sys.getsizeof(self.square_masks) + sum(map(sys.getsizeof, self.square_masks)))


def balanced_sum_interval(n: int) -> tuple[int, int]:
    """Valid under the declared promise q<p<=2q; entirely computed from N."""
    return ceil_sqrt(4 * n), isqrt(9 * n // 2)


def budgeted_sum_sieve(n: int, lower: int, upper: int, candidate_budget: int,
                       index: ResidueIndex) -> dict[str, Any]:
    """Search the explicit interval, using only N and public algorithm parameters.

    Each candidate is s == N+1 (mod 4).  Small-prime square tests are necessary
    conditions; only an exact integer-square and product test returns factors.
    Budget exhaustion always returns 'unknown'.  'unknown' after interval
    exhaustion means no proper factorization was found in this supplied interval.
    """
    setup_start = perf_counter()
    if n < 3 or n % 2 == 0 or lower < 0 or upper < lower or candidate_budget < 0:
        raise ValueError("Odd N>=3, 0<=lower<=upper, and a nonnegative budget are required")
    lower = max(lower, ceil_sqrt(4 * n))
    start = lower + ((n + 1 - lower) % 4)
    residues = tuple(n % ell for ell in index.moduli)
    possible_count = max(0, (upper - start) // 4 + 1)
    common = {
        "N": n, "bits": n.bit_length(), "lower": lower, "upper": upper,
        "start_sum": start, "sum_stride": 4, "candidate_budget": candidate_budget,
        "interval_candidates": possible_count, "candidate_tests": 0,
        "square_test_survivors": 0, "factors": None,
    }
    for ell, r in zip(index.moduli, residues):
        if r == 0 and ell < n:
            verify_start = perf_counter()
            p, q = max(ell, n // ell), min(ell, n // ell)
            assert p * q == n and q > 1
            verify_seconds = perf_counter() - verify_start
            return {**common, "status": "factored", "reason": "small_base_prime_divides_N",
                    "factors": [p, q], "T_setup_seconds": perf_counter() - setup_start - verify_seconds,
                    "T_online_seconds": 0.0, "T_verify_seconds": verify_seconds}
    setup_seconds = perf_counter() - setup_start
    online_start, verify_seconds = perf_counter(), 0.0
    count, survivors = 0, 0
    factors = None
    for s in range(start, upper + 1, 4):
        if count >= candidate_budget:
            break
        count += 1
        if not all(mask[(s * s - 4 * r) % ell] for ell, r, mask in
                   zip(index.moduli, residues, index.square_masks)):
            continue
        survivors += 1
        verify_start = perf_counter()
        factors = decode_sum(n, s)
        verify_seconds += perf_counter() - verify_start
        if factors is not None:
            break
    online_seconds = max(0.0, perf_counter() - online_start - verify_seconds)
    status = "factored" if factors is not None else "unknown"
    reason = ("exact_square_and_product_verified" if factors is not None else
              "budget_exhausted" if count < possible_count else "interval_exhausted")
    return {**common, "status": status, "reason": reason,
            "factors": list(factors) if factors is not None else None,
            "candidate_tests": count, "square_test_survivors": survivors,
            "T_setup_seconds": setup_seconds, "T_online_seconds": online_seconds,
            "T_verify_seconds": verify_seconds}


def solve_balanced(n: int, candidate_budget: int, index: ResidueIndex) -> dict[str, Any]:
    """N-only wrapper with a declared balance promise; not a proof of that promise."""
    interval_start = perf_counter()
    lo, hi = balanced_sum_interval(n)
    interval_seconds = perf_counter() - interval_start
    result = budgeted_sum_sieve(n, lo, hi, candidate_budget, index)
    result["T_setup_seconds"] += interval_seconds
    result["balance_promise"] = "distinct odd primes q<p<=2q"
    return result


def generate_inputs(seed: int = SEED, repetitions: int = 4) -> list[dict[str, Any]]:
    """Deterministic labelled data. Labels are held only by the outer verifier."""
    rng, inputs, seen = random.Random(seed), [], set()
    for bits in BIT_SIZES:
        scale = 1 << (bits // 2)
        for family in ("close", "separated"):
            added = 0
            while added < repetitions:
                permille = rng.randint(730, 770) if family == "close" else rng.randint(580, 620)
                q = next_prime(scale * permille // 1000)
                p_start = q + 3 + 2 * rng.randrange(8) if family == "close" else 17 * q // 10 + 2 * rng.randrange(8)
                p = next_prime(p_start)
                n = p * q
                if n.bit_length() != bits or n in seen or not q < p <= 2 * q:
                    continue
                seen.add(n)
                inputs.append({"case": f"b{bits}-{family}-{added + 1}", "bits": bits,
                               "family": family, "N": n, "expected_p": p, "expected_q": q})
                added += 1
    return inputs


def illustrations(index: ResidueIndex) -> list[dict[str, Any]]:
    out = []
    for n, p, q in ((10403, 103, 101), (15481, 137, 113)):
        result = solve_balanced(n, DEFAULT_BUDGET, index)
        assert result["factors"] == [p, q]
        small_fibers = []
        for ell in (3, 5, 7, 11, 13, 17, 19):
            sums = sorted(unit_fibers(ell)[n % ell])
            small_fibers.append({"modulus": ell, "N_residue": n % ell, "sum_residues": sums})
        crt_modulus = 4 * 3 * 5 * 7 * 11
        crt_sums = sorted(unit_fibers(crt_modulus)[n % crt_modulus])
        lo, hi = balanced_sum_interval(n)
        survivors = [s for s in range(lo, hi + 1) if s % crt_modulus in crt_sums]
        out.append({"N": n, "expected_factors_for_verification": [p, q],
                    "solver": result, "small_prime_fibers": small_fibers,
                    "CRT_modulus": crt_modulus, "CRT_sum_class_count": len(crt_sums),
                    "CRT_class_density": len(crt_sums) / crt_modulus,
                    "CRT_surviving_sums_in_balance_interval": survivors})
    return out


def machine_record() -> dict[str, Any]:
    cpu_model = "unavailable"
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.exists():
        for line in cpuinfo.read_text().splitlines():
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    return {"python": platform.python_version(), "implementation": platform.python_implementation(),
            "platform": platform.platform(), "machine": platform.machine(), "cpu_model": cpu_model,
            "logical_cpus_visible": os.cpu_count(), "timer": "time.perf_counter",
            "execution": "single process; one measured pass; shared virtualized host; no CPU pinning"}


def write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    with path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        for row in rows:
            writer.writerow({key: json.dumps(value) if isinstance(value, (list, dict)) else value
                             for key, value in row.items()})


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[2] / "artifacts" / "missing-sum")
    parser.add_argument("--budget", type=int, default=DEFAULT_BUDGET)
    args = parser.parse_args()
    if args.budget < 0:
        parser.error("--budget must be nonnegative")
    args.output.mkdir(parents=True, exist_ok=True)
    started = perf_counter()
    check_start = perf_counter()
    checks = finite_checks()
    check_seconds = perf_counter() - check_start
    build_start = perf_counter()
    index = ResidueIndex.build(BASE_PRIMES)
    build_seconds = perf_counter() - build_start
    generation_start = perf_counter()
    inputs = generate_inputs()
    generation_seconds = perf_counter() - generation_start
    rows = []
    for item in inputs:
        # This call is deliberately limited to N, the public budget, and a shared index.
        result = solve_balanced(item["N"], args.budget, index)
        if result["status"] == "factored":
            assert result["factors"] == [item["expected_p"], item["expected_q"]]
        else:
            assert result["factors"] is None
        rows.append({"case": item["case"], "family": item["family"], **result})
    # Exact interval and zero-budget behavior must be visible, not silent failure.
    no_budget = solve_balanced(10403, 0, index)
    assert no_budget["status"] == "unknown" and no_budget["reason"] == "budget_exhausted"
    interval_miss = budgeted_sum_sieve(10403, 208, 216, 10, index)
    assert interval_miss["status"] == "unknown" and interval_miss["reason"] == "interval_exhausted"
    examples = illustrations(index)

    totals = {key: sum(row[key] for row in rows) for key in
              ("T_setup_seconds", "T_online_seconds", "T_verify_seconds", "candidate_tests", "square_test_survivors")}
    count = len(rows)
    total_runtime = perf_counter() - started
    peak_rss_raw = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_rss_bytes = peak_rss_raw if sys.platform == "darwin" else peak_rss_raw * 1024
    manifest = json.dumps(inputs, sort_keys=True, separators=(",", ":")).encode()
    record = {
        "title": "The Missing Sum: finite verification and public-input residue sieve",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "machine": machine_record(),
        "seed": SEED, "generator_repetitions_per_family_and_bit_size": 4,
        "input_manifest_sha256": hashlib.sha256(manifest).hexdigest(),
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "checks": checks,
        "finite_check_elapsed_seconds": check_seconds,
        "input_generation_elapsed_seconds": generation_seconds,
        "shared_index": {"base_primes": BASE_PRIMES, "T_build_seconds": build_seconds,
                         "payload_bytes": index.payload_bytes(),
                         "retained_python_bytes_upper_count": index.retained_python_bytes(),
                         "representation": "one byte per quadratic-residue flag, plus Python containers"},
        "cost_model": {
            "bit_complexity": "Let b=bit_length(N), k=#base primes, P=sum(base primes), C=#candidate sums. With schoolbook arithmetic the implemented sieve has O(P*log(P)^2) build-bit-cost upper bound, O(k*b^2) setup upper bound, O(C*k*b^2) online upper bound, and O(R*b^2) verification for R square-test survivors. Bounds are conservative and include arbitrary-precision operands; they do not treat N as one machine word.",
            "space": "Index payload is P bytes in this implementation (P bits suffice abstractly); solver working integers use O(b + k*log(max(base primes))) bits, excluding Python object overhead, input/output records and the retained index.",
            "T_verify_definition": "Sum of exact integer-square/discriminant/parity/product-check time over all sieve survivors; excluded from T_online.",
            "T_setup_definition": "N-only balanced-interval computation, validation, N residues, and first congruent sum; excludes test-data generation.",
            "T_build_definition": "One shared residue-index construction including its small-prime validation; reused for all measured inputs.",
            "first_query": "T_build + T_setup + T_online + T_verify",
            "amortized_Q_queries": "T_build/Q + mean(T_setup + T_online + T_verify)",
            "peak_memory": "Measured maximum RSS of the entire Python verification process, including interpreter, finite checks, all data records and benchmark; not a per-query measurement.",
            "limitations": "Tiny 20-40 bit synthetic semiprimes; no RSA challenge factorization, performance projection, optimized implementation, or general polynomial-time claim."
        },
        "benchmark": {"query_count": count, "candidate_budget_per_query": args.budget,
                      "factored": sum(row["status"] == "factored" for row in rows),
                      "unknown": sum(row["status"] == "unknown" for row in rows),
                      "totals": totals,
                      "first_measured_query_seconds_including_build": build_seconds + sum(rows[0][key] for key in ("T_setup_seconds", "T_online_seconds", "T_verify_seconds")),
                      "amortized_seconds_per_query_including_build": (build_seconds + sum(totals[key] for key in ("T_setup_seconds", "T_online_seconds", "T_verify_seconds"))) / count,
                      "results": rows},
        "illustrations": examples,
        "budget_behavior_checks": {"zero_budget": no_budget, "excluded_true_sum": interval_miss},
        "complete_run_elapsed_seconds_before_serialization": total_runtime,
        "process_peak_rss_bytes": peak_rss_bytes,
        "verification_labels_not_passed_to_solver": inputs,
        "prior_art": [
            {"author": "Markus Hittmeir", "title": "Integer Factorization as Subset-Sum Problem",
             "url": "https://arxiv.org/abs/2205.10074", "relevance": "Lemma 3.4, Lemma 3.6, Remark 3.8 and Section 4: residue-image counts, CRT, polynomial images and Fermat sieving."},
            {"author": "Kiran S. Kedlaya", "title": "Notes on analytic number theory, Chapter 4",
             "url": "https://kskedlaya.org/ant/chap-primes-in-ap.html", "relevance": "Theorem 4.2 (Dirichlet) realizes each unit-residue pair by distinct primes."}
        ]
    }
    write_csv(args.output / "benchmark.csv", rows)
    write_csv(args.output / "inputs.csv", inputs)
    (args.output / "verification.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({"output": str(args.output), "checks": checks,
                      "benchmark_summary": {key: value for key, value in record["benchmark"].items() if key != "results"},
                      "shared_index": record["shared_index"], "process_peak_rss_bytes": peak_rss_bytes,
                      "complete_run_seconds": total_runtime}, indent=2))


if __name__ == "__main__":
    main()
