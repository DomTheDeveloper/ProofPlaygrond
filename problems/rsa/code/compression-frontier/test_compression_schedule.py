#!/usr/bin/env python3
"""Reproduce exact parameter tests; no factor recovery. Dom the Developer."""
from __future__ import annotations

import argparse
from dataclasses import replace
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import random
import time

from compression_schedule import (
    capacity, ceil_nth_root, construct, construct_sum, feasible, floor_nth_root,
    term_caps, verify_certificate,
)


def brute_budget(n: int, u: int, v: int) -> tuple[int, int, int]:
    """Independent exhaustive search of the original four inequalities.

    It suffices to search r <= N: replacing a larger r by N preserves both
    N constraints when B,t >= 1 and only reduces the compression cost.
    """
    for t in range(1, n + 1):
        for r in range(1, n + 1):
            if n > t**4 * r or r**u > t**v:
                continue
            for baby in range(1, t + 1):
                if n <= t**2 * baby**2 * r:
                    return t, r, baby
    raise AssertionError("t=N, r=B=1 must be feasible")


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("results"))
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    started = time.perf_counter()
    counts: dict[str, int] = {}
    # Incremental root oracle shares neither binary search nor its bit bounds.
    counts["root_pairs"] = 0
    for degree in range(1, 13):
        root = 0
        for n in range(8193):
            while (root + 1)**degree <= n:
                root += 1
            assert floor_nth_root(n, degree) == root
            assert ceil_nth_root(n, degree) == root + (root**degree < n)
            counts["root_pairs"] += 1

    ratios = [(1, 1), (1, 2), (1, 3), (2, 3), (2, 5),
              (3, 4), (3, 5), (1, 8), (1, 96), (2, 1)]
    small = []
    for u, v in ratios:
        for n in range(1, 257):
            result = construct(n, Fraction(u, v))
            brute, brute_r, brute_b = brute_budget(n, u, v)
            caps = term_caps(n, u, v, result.r, result.baby)
            assert result.budget == brute
            assert verify_certificate(result)
            assert max(caps) == brute and sum(caps) <= 4 * brute
            small.append({"N": n, "u": u, "v": v, "budget": brute,
                          "r": result.r, "B": result.baby,
                          "brute_r": brute_r, "brute_B": brute_b})
    counts["exhaustive_minimum_cases"] = len(small)
    write_json(args.output / "small-minima.json", small)

    counts["independent_term_budget_equivalences"] = 0
    for u, v in ratios:
        for n in range(1, 33):
            for r in range(1, 9):
                for baby in range(1, 5):
                    caps = term_caps(n, u, v, r, baby)
                    for t in range(1, 5):
                        assert (max(caps) <= t) == feasible(n, u, v, r, baby, t)
                        counts["independent_term_budget_equivalences"] += 1

    counts["general_capacity_boundaries"] = 0
    for u, v in ratios:
        for t in range(1, 17):
            edge = capacity(t, u, v)
            assert construct(edge, Fraction(u, v)).budget == t
            assert construct(edge + 1, Fraction(u, v)).budget == t + 1
            counts["general_capacity_boundaries"] += 2

    counts["sixth_power_boundaries"] = 0
    for t in range(1, 513):
        for delta in (-1, 0, 1):
            n = t**6 + delta
            if n == 0:
                continue
            result = construct(n)
            assert result.budget == t + (delta == 1)
            counts["sixth_power_boundaries"] += 1

    counts["exact_power_families"] = 0
    for u in range(1, 5):
        for v in range(1, 9):
            for k in range(1, 33):
                result = construct(k**(4 * u + v), Fraction(u, v))
                assert (result.budget, result.r, result.baby) == (k**u, k**v, k**u)
                counts["exact_power_families"] += 1

    counts["rational_rescalings"] = 0
    for u, v in ratios:
        for t in range(13):
            for scale in range(1, 5):
                assert capacity(t, u, v) == capacity(t, scale * u, scale * v)
                counts["rational_rescalings"] += 1

    for n, u, v in [(33, 2, 3), (17, 2, 1)]:
        assert n**u <= 2**(4 * u + v)
        assert capacity(2, u, v) < n
        assert construct(n, Fraction(u, v)).budget == 3
    counts["rounding_counterexamples"] = 2
    assert feasible(2, 1, 2, 1, 1, 2)
    assert feasible(2, 1, 2, 4, 2, 2)
    assert construct(2).budget == 2
    counts["nonunique_parameter_examples"] = 1

    good = construct(65)
    bad = [replace(good, budget=good.budget - 1),
           replace(good, r=good.r + 1),
           replace(good, baby=good.baby - 1),
           replace(good, previous_r=good.previous_r + 1),
           replace(good, n=0), replace(good, r=True)]
    assert all(not verify_certificate(item) for item in bad)
    counts["rejected_certificate_mutations"] = len(bad)
    invalid = [lambda: floor_nth_root(-1, 2), lambda: floor_nth_root(2, 0),
               lambda: construct(0), lambda: construct(-1), lambda: construct(True),
               lambda: construct(4, "0"), lambda: construct(4, "-1/2"),
               lambda: construct(4, "1/0"), lambda: capacity(-1, 1, 2),
               lambda: floor_nth_root(1.5, 2), lambda: floor_nth_root(2, True),
               lambda: capacity(1.5, 1, 2), lambda: term_caps(1.0, 1, 2, 1, 1),
               lambda: construct(4, 0.1), lambda: construct_sum(0)]
    for operation in invalid:
        try:
            operation()
        except (ValueError, ZeroDivisionError):
            pass
        else:
            raise AssertionError("invalid input was accepted")
    counts["rejected_invalid_inputs"] = len(invalid)
    assert not feasible(1.5, 1, 2, 1, 1, 2)
    assert not feasible(True, 1, 2, 1, 1, 2)

    counts["sharp_sum_witnesses"] = 0
    for k in range(1, 65):
        n = 144 * k**6
        caps = term_caps(n, 1, 2, 9 * k**2, 2 * k)
        assert caps == (2 * k, 3 * k, 2 * k, 2 * k)
        assert 16 * sum(caps)**6 == 59049 * n
        counts["sharp_sum_witnesses"] += 1
    canonical = construct(144)
    assert sum(term_caps(144, 1, 2, canonical.r, canonical.baby)) == 10
    assert sum(term_caps(144, 1, 2, 9, 2)) == 9

    counts["rounded_sum_cases"] = 0
    for n in range(1, 4097):
        result = construct_sum(n)
        assert 16 * result["sum_of_term_caps"]**6 >= 59049*n
        assert result["sum_of_term_caps"] <= result["sum_budget"]
        counts["rounded_sum_cases"] += 1

    seed = 20261202
    rng = random.Random(seed)
    large = []
    for bits in (64, 128, 256, 512, 1024, 2048, 4096, 8192):
        for u, v in ((1, 2), (2, 3), (1, 8), (1, 96)):
            n = rng.getrandbits(bits) | (1 << (bits - 1))
            before = time.perf_counter()
            result = construct(n, Fraction(u, v))
            elapsed = time.perf_counter() - before
            assert verify_certificate(result)
            caps = term_caps(n, u, v, result.r, result.baby)
            assert max(caps) == result.budget
            record = result.as_dict()
            record.update(bits=bits, construction_seconds=elapsed,
                          term_caps=caps, arithmetic_only=True)
            large.append(record)
    counts["large_integer_parameter_cases"] = len(large)
    write_json(args.output / "large-parameter-cases.json", large)

    here = Path(__file__).resolve().parent
    hashes = {name: hashlib.sha256((here / name).read_bytes()).hexdigest()
              for name in ("compression_schedule.py", "test_compression_schedule.py")}
    report = {"status": "passed", "python": platform.python_version(),
              "seed": seed, "counts": counts, "source_sha256": hashes,
              "elapsed_seconds": time.perf_counter() - started,
              "scope": "Exact integer cost-model parameters; no integer factoring.",
              "timing_scope": "Single-run parameter arithmetic, not a speed benchmark.",
              "brute_force_domain": {"N": [1, 256], "ratios": ratios},
              "root_domain": {"N": [0, 8192], "degree": [1, 12]},
              "large_widths": [64, 128, 256, 512, 1024, 2048, 4096, 8192]}
    write_json(args.output / "integer-tests.json", report)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
