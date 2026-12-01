"""Independent correctness, budget, and heldout checks for the bounded solver.

This is an outer test harness.  It constructs and retains reference factors,
but passes only N and public budgets to the solver for every heldout case.
Actual repository challenge inputs are deliberately not loaded or attempted.
Run with Python 3.10+ and SymPy installed for fixture generation.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, replace
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
import platform
import sys
import time
import traceback


HERE = Path(__file__).resolve().parent
RSA_ROOT = HERE.parent.parent
DEFAULT_OUTPUT = RSA_ROOT / "artifacts" / "challenge-solver" / "checks.json"


def independent_trial_divisor(n: int) -> int | None:
    """Deliberately plain reference, independent of all solver code."""
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return d
    return None


def integer_root(value: int, degree: int) -> int:
    lo, hi = 0, value + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**degree <= value:
            lo = mid
        else:
            hi = mid
    return lo


def ceil_sqrt(n: int) -> int:
    r = isqrt(n)
    return r + (r*r < n)


def assert_valid_result(n: int, result: dict) -> None:
    assert result["status"] in ("factored", "unknown", "prime"), result
    if result["status"] == "factored":
        factors = result["factors"]
        assert isinstance(factors, (list, tuple)) and len(factors) == 2, result
        p, q = map(int, factors)
        assert p >= q > 1 and p < n and p*q == n and n % p == 0, result
    else:
        assert not result.get("factors"), result


def stable_seed(tag: str, modulus: int) -> int:
    return int.from_bytes(hashlib.sha256(tag.encode("ascii")).digest(), "big") % modulus


def heldout_cases() -> list[dict]:
    """Fixed deterministic cohort; no search for cases that a solver can split.

    Two cases of each family at 20/32/48/64 bits, then two easy, near, and
    small-ratio cases at 128/512/2048 bits.  Prime generation is wholly outside
    the solver.  Every N has exactly its requested bit length.
    """
    import sympy

    cases = []
    sizes = ((20, 32, 48, 64), (128, 512, 2048))
    families = (("easy", "near", "ratio", "smooth", "generic"),
                ("easy", "near", "ratio"))
    for bits_group, family_group in zip(sizes, families):
        for bits in bits_group:
            threshold = 1 << (bits-1)
            base = ceil_sqrt(threshold)
            for family in family_group:
                for index in range(2):
                    tag = f"factor-solver-heldout-v1/{family}/{bits}/{index}"
                    if family == "easy":
                        q = (47, 83)[index]
                        p = int(sympy.nextprime((threshold+q-1)//q + stable_seed(tag, 1000)))
                    elif family == "near":
                        q = int(sympy.nextprime(base + index*max(64, base//32)
                                               + stable_seed(tag, min(1000, max(2, base//64)))))
                        p = int(sympy.nextprime(q + 1))
                    elif family == "ratio":
                        ratio = (2, 3)[index]
                        q = int(sympy.nextprime(ceil_sqrt((threshold+ratio-1)//ratio)
                                               + stable_seed(tag, 100)))
                        p = int(sympy.nextprime(ratio*q + 1))
                    elif family == "smooth":
                        q = (1009, 2017)[index]
                        p = int(sympy.nextprime((threshold+q-1)//q + stable_seed(tag, 100)))
                    else:
                        numerator = 700 + 150*index + stable_seed(tag+"/q", 50)
                        q = int(sympy.nextprime(base*numerator//1000))
                        p0 = (threshold+q-1)//q
                        p = int(sympy.nextprime(p0*(1000+stable_seed(tag+"/p", 125))//1000))
                    p, q = max(p, q), min(p, q)
                    n = p*q
                    assert p != q and bool(sympy.isprime(p)) and bool(sympy.isprime(q))
                    assert n.bit_length() == bits, (tag, n.bit_length())
                    cases.append({"id": tag, "family": family, "bits": bits,
                                  "N": n, "truth": (p, q)})
    assert len(cases) == 58
    assert len({row["N"] for row in cases}) == len(cases)
    return cases


class CheckLog:
    def __init__(self):
        self.rows = []

    def run(self, name, function):
        started = time.perf_counter()
        try:
            detail = function()
            row = {"name": name, "passed": True, "detail": detail}
        except Exception as error:
            row = {"name": name, "passed": False,
                   "error": f"{type(error).__name__}: {error}",
                   "traceback": traceback.format_exc()}
        row["wall_seconds"] = time.perf_counter()-started
        self.rows.append(row)
        print(f"{name}: {'PASS' if row['passed'] else 'FAIL'}", flush=True)
        return row


def source_hashes() -> dict[str, str]:
    paths = [Path(__file__), HERE / "factor_solver.py",
             HERE / "conventional_factors.py", HERE / "residues.py",
             RSA_ROOT / "code" / "residue-lifts" / "rounded_hints.py",
             RSA_ROOT / "code" / "residue-lifts" / "engine.py",
             RSA_ROOT / "code" / "residue-lifts" / "compressed.py"]
    return {str(path.relative_to(RSA_ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in paths}


def expect_invalid(function) -> str:
    try:
        function()
    except (TypeError, ValueError) as error:
        return type(error).__name__
    raise AssertionError("invalid input was accepted")


def basic_checks(log, SolverBudget, solve_factor, zero):
    def exhaustive():
        budget = replace(zero, trial_limit=128)
        primes = composites = squares = 0
        for n in range(2, 4097):
            expected = independent_trial_divisor(n)
            result = solve_factor(n, budget=budget)
            assert_valid_result(n, result)
            if expected is None:
                assert result["status"] == "prime", (n, result)
                primes += 1
            else:
                assert result["status"] == "factored", (n, expected, result)
                composites += 1
                squares += isqrt(n)**2 == n
        return {"inclusive_range": [2, 4096], "integers": 4095,
                "primes": primes, "composites": composites, "squares": squares,
                "oracle": "independent exhaustive trial division"}
    log.run("complete_small_range", exhaustive)

    def disabled_and_divisors():
        n = 1009*1013
        result = solve_factor(n, budget=zero)
        assert_valid_result(n, result)
        assert result["status"] == "unknown", result
        bad = (0, 1, -1, n, -n, n+1, 2*n)
        for d in bad:
            try:
                result = solve_factor(n, budget=zero, known_divisors=(d,))
            except (TypeError, ValueError):
                continue
            assert_valid_result(n, result)
            assert result["status"] != "factored", (d, result)
        result = solve_factor(n, budget=zero, known_divisors=(1, 1009, n))
        assert_valid_result(n, result)
        assert result["status"] == "factored", result
        for n in (15, 3*5*7, 7*11*13):
            result = solve_factor(n, budget=zero)
            assert_valid_result(n, result)
            assert result["status"] == "factored", (n, result)
        for n in (49, 1013**2, (31*37)**2):
            result = solve_factor(n, budget=zero)
            assert_valid_result(n, result)
            assert result["status"] == "factored", (n, result)
        return {"zero_search_budget_status": "unknown",
                "trivial_divisors_tested": list(bad),
                "combined_period_divides_N_cases": [15, 105, 1001],
                "square_cases": [49, 1013**2, (31*37)**2]}
    log.run("zero_caps_known_divisors_and_gcd_edge", disabled_and_divisors)

    def malformed():
        rejected = 0
        for n in (0, 1, -1, True, 12.5, "15"):
            expect_invalid(lambda n=n: solve_factor(n, budget=zero))
            rejected += 1
        for field in ("trial_limit", "sum_positions", "sum_candidates", "pm1_bound",
                      "rho_steps", "rho_restarts", "multiplier_count", "multiplier_steps",
                      "hint_candidates"):
            for value in (-1, True, 1.5):
                expect_invalid(lambda field=field, value=value:
                               solve_factor(1009*1013, budget={field: value}))
                rejected += 1
        for interval in ((10, 9), (1,), (False, 20), (1, 20.5)):
            expect_invalid(lambda interval=interval:
                           solve_factor(1009*1013, budget=zero, sum_interval=interval))
            rejected += 1
        for candidate in (2.0, "1009", True):
            expect_invalid(lambda candidate=candidate:
                           solve_factor(1009*1013, budget=zero, known_divisors=(candidate,)))
            rejected += 1
        for deadline in (float("nan"), float("inf"), True, 10**1000):
            expect_invalid(lambda deadline=deadline:
                           solve_factor(1009*1013, budget=zero, deadline=deadline))
            rejected += 1
        return {"invalid_inputs_rejected": rejected}
    log.run("input_validation", malformed)

    def deterministic():
        cases = ((101, replace(zero, trial_limit=32)),
                 (1009*1013, zero),
                 (1009*1013, replace(zero, sum_positions=256, sum_candidates=64)))
        for n, budget in cases:
            first = solve_factor(n, budget=budget)
            second = solve_factor(n, budget=budget)
            assert first == second, (first, second)
            assert_valid_result(n, first)
        return {"identical_repeated_results": len(cases), "measure": False}
    log.run("deterministic_default_results", deterministic)

    def isolated():
        cases = [
            ("p_minus_1", 97*1019, replace(zero, pm1_bound=32, pm1_bases=(2,))),
            ("brent_rho", 1000003*1000033,
             replace(zero, rho_steps=65536, rho_restarts=4)),
            ("multiplier_fermat", 1009*3037,
             replace(zero, multiplier_count=3, multiplier_steps=1)),
            ("multiplier_fermat_even_k", 1009*2027,
             replace(zero, multiplier_count=2, multiplier_steps=1)),
        ]
        records = []
        for name, n, budget in cases:
            result = solve_factor(n, budget=budget)
            assert_valid_result(n, result)
            assert result["status"] == "factored", (name, result)
            records.append({"isolated_stage": name, "N": str(n), "result": result})
        return records
    log.run("isolated_conventional_stage_recoveries", isolated)


def hint_checks(log, solve_factor, zero):
    def hints():
        pairs = ((1013, 1009), (10007, 1009), (1000033, 1000003))
        families = ((1, -1, 1), (1, -1, 2), (1, -1, 3),
                    (2, -1, 4), (3, 1, 2), (5, 3, 2))
        checks = 0
        for p, q in pairs:
            n = p*q
            for alpha, beta, degree in families:
                truth = integer_root(alpha*p**degree + beta*q**degree, degree)
                for error, delta in ((0, 0), (3, -3), (3, 3)):
                    hint = {"value": truth+delta, "error": error,
                            "alpha": alpha, "beta": beta, "degree": degree,
                            "odd_only": bool(n % 2)}
                    result = solve_factor(n, budget=replace(zero, hint_candidates=64), hint=hint)
                    assert_valid_result(n, result)
                    assert result["status"] == "factored", (p, q, hint, result)
                    checks += 1
        n = 1009*1013
        for hint in ({"value": 0}, {"value": -10}, {"value": n*n}):
            result = solve_factor(n, budget=replace(zero, hint_candidates=64), hint=hint)
            assert_valid_result(n, result)
            assert result["status"] == "unknown", (hint, result)
        result = solve_factor(n, budget=zero,
                              hint={"value": isqrt(1013**2-1009**2)})
        assert result["status"] == "unknown", result
        invalid_hints = [
            {}, {"value": 2, "error": -1}, {"value": 2.5},
            {"value": 2, "degree": 0}, {"value": 2, "degree": True},
            {"value": 2, "alpha": 0}, {"value": 2, "alpha": 1, "beta": 1},
            {"value": 2, "alpha": 1, "beta": -2},
        ]
        for hint in invalid_hints:
            expect_invalid(lambda hint=hint:
                           solve_factor(n, budget=replace(zero, hint_candidates=64), hint=hint))
        expect_invalid(lambda: solve_factor(2*1019, budget=replace(zero, hint_candidates=64),
                                            hint={"value": 2, "odd_only": True}))
        return {"certified_exact_or_error_endpoint_recoveries": checks,
                "inconsistent_hints_return_unknown": 3,
                "zero_hint_budget": "unknown", "invalid_hints_rejected": len(invalid_hints)+1,
                "truth_generated_in_outer_harness": True}
    log.run("rounded_hint_boundaries_and_errors", hints)


def run_heldout(solve_factor, zero):
    budget = replace(zero, trial_limit=100, sum_positions=256, sum_candidates=64,
                     pm1_bound=100, pm1_bases=(2, 3), rho_steps=8192,
                     rho_restarts=4, multiplier_count=8, multiplier_steps=16,
                     hint_candidates=128)
    generated_at = time.perf_counter()
    cases = heldout_cases()
    generation_seconds = time.perf_counter()-generated_at
    rows = []
    for case in cases:
        n = case["N"]
        start = time.perf_counter()
        result = solve_factor(n, budget=budget, measure=True)
        elapsed = time.perf_counter()-start
        assert_valid_result(n, result)
        p, q = case["truth"]
        if result["status"] == "factored":
            assert tuple(map(int, result["factors"])) == (p, q), (case, result)
        assert result["status"] != "prime", (case, result)
        rows.append({"id": case["id"], "family": case["family"], "bits": case["bits"],
                     "N": str(n), "reference_factors": [str(p), str(q)],
                     "status": result["status"], "wall_seconds": elapsed, "result": result})
        print(f"heldout {case['family']} {case['bits']} {case['id'].rsplit('/',1)[-1]}: "
              f"{result['status']}", flush=True)
    summaries = []
    for bits in (20, 32, 48, 64, 128, 512, 2048):
        for family in ("easy", "near", "ratio", "smooth", "generic"):
            selected = [row for row in rows if row["bits"] == bits and row["family"] == family]
            if selected:
                summaries.append({"bits": bits, "family": family, "cases": len(selected),
                                  "factored": sum(row["status"] == "factored" for row in selected),
                                  "unknown": sum(row["status"] == "unknown" for row in selected),
                                  "total_wall_seconds": sum(row["wall_seconds"] for row in selected)})
    return {"generation": "fixed SHA-256-derived offsets; SymPy nextprime outside the solver",
            "solver_inputs": "N and the common public budget only; no hint, interval, or reference divisor",
            "selection": "two prespecified cases per size/family; no success-based selection",
            "timing_context": (
                "Single-process calls after functional checks; shared indices and modules may be warm. "
                "Calls use measure=True, including its accounting overhead. Fixture generation is "
                "timed separately. These timings are not a cold or general factoring benchmark."
            ),
            "prime_validation": (
                "SymPy isprime/nextprime; large generated factors are probable primes, "
                "not accompanied by primality certificates. Every product, requested "
                "bit length, and recovered proper split is checked exactly."
            ),
            "generation_seconds": generation_seconds, "budget": asdict(budget),
            "cases": rows, "summary": summaries}


def conventional_checks(log):
    from conventional_factors import (pollard_pm1, pollard_brent, multiplied_fermat,
                                      PM1_MAX_BOUND, MAX_MULTIPLIERS)

    def check_factor(n, result):
        d = result["factor"]
        if d is not None:
            assert 1 < d < n and n % d == 0, (n, result)

    def caps():
        n = 1000003*1000033
        rows = []
        for cap in (0, 1, 2, 7, 31, 257):
            for restarts in (0, 1, 4):
                result = pollard_brent(n, cap, restarts)
                check_factor(n, result)
                assert result["counts"]["f_evaluations"] <= cap, result
                assert result["counts"]["restarts_started"] <= restarts, result
                if cap == 0 or restarts == 0:
                    assert result["factor"] is None, result
                    assert not any(result["counts"].values()), result
                rows.append({"max_steps": cap, "restarts": restarts,
                             "f_evaluations": result["counts"]["f_evaluations"],
                             "factor_found": result["factor"] is not None})
        zero_results = [pollard_pm1(n, 0, (2,)), pollard_pm1(n, 100, ()),
                        multiplied_fermat(n, 0, 10), multiplied_fermat(n, 10, 0)]
        for result in zero_results:
            assert result["factor"] is None and not any(result["counts"].values()), result
        expired = time.perf_counter()-1
        deadline_results = [pollard_pm1(n, 100, (2,), deadline=expired),
                            pollard_brent(n, 100, 4, deadline=expired),
                            multiplied_fermat(n, 10, 10, deadline=expired)]
        for result in deadline_results:
            assert result["factor"] is None and result["reason"] == "deadline", result
            assert not any(result["counts"].values()), result
        setup_limits = [pollard_pm1(n, PM1_MAX_BOUND+1, (2,)),
                        multiplied_fermat(n, MAX_MULTIPLIERS+1, 10)]
        for result in setup_limits:
            assert result["factor"] is None and result["reason"] == "setup_limit", result
            assert not any(result["counts"].values()), result
        return {"global_rho_caps": rows, "additional_zero_cap_cases": len(zero_results),
                "expired_deadlines": len(deadline_results),
                "setup_limits_without_search": len(setup_limits)}
    log.run("conventional_caps_and_deadlines", caps)

    def saturation():
        no_split = pollard_pm1(31*61, 5, (2,))
        assert no_split["factor"] is None, no_split
        assert no_split["counts"]["saturated_blocks"] > 0, no_split
        recovered = pollard_pm1(17*257, 16, (2,))
        check_factor(17*257, recovered)
        assert recovered["factor"] is not None, recovered
        assert recovered["counts"]["saturated_blocks"] > 0, recovered
        assert recovered["counts"]["replay_pow_calls"] > 0, recovered
        return {"saturated_without_split": no_split, "prime_power_replay_recovery": recovered}
    log.run("pminus1_saturation_and_replay", saturation)

    def cache_isolation():
        for function in (lambda: pollard_pm1(97*1019, 32, (2,)),
                         lambda: multiplied_fermat(1009*2027, 2, 1)):
            first = function()
            second = function()
            assert first == second, (first, second)
            first["preprocessing"]["sieve_slots"] = -100
            third = function()
            assert third == second, (second, third)
        return {"warm_cache_identical": 2, "returned_metadata_does_not_mutate_cache": 2}
    log.run("conventional_cache_result_isolation", cache_isolation)

    def multipliers():
        records = []
        for n, count in ((1009*2027, 2), (1009*3037, 3)):
            result = multiplied_fermat(n, count, 1)
            check_factor(n, result)
            assert result["factor"] is not None, result
            assert result["counts"]["square_tests"] <= count, result
            assert result["counts"]["multipliers_started"] <= count, result
            records.append({"N": str(n), "result": result})
        return records
    log.run("multiplier_only_even_and_odd_ratios", multipliers)

    def scalar_and_sieved():
        from conventional_factors import multiplied_fermat_scalar

        def endpoints(result):
            keys = ("multiplier", "kind", "low", "requested_high",
                    "completed_high", "next_a", "complete")
            return [{key: row.get(key) for key in keys} for row in result.get("coverage", [])]

        ns = list(range(2, 130)) + [1009*2027, 1009*3037, 101*199, 101*307]
        recovered = 0
        scalar_tests = sieved_tests = 0
        for n in ns:
            scalar = multiplied_fermat_scalar(n, 13, 16)
            sieved = multiplied_fermat(n, 13, 16)
            check_factor(n, scalar)
            check_factor(n, sieved)
            assert scalar["factor"] == sieved["factor"], (n, scalar, sieved)
            assert endpoints(scalar) == endpoints(sieved), (n, scalar, sieved)
            assert sieved["counts"]["square_tests"] <= scalar["counts"]["square_tests"], (n, scalar, sieved)
            assert sieved["counts"]["square_tests"] <= 13*16, sieved
            recovered += scalar["factor"] is not None
            scalar_tests += scalar["counts"]["square_tests"]
            sieved_tests += sieved["counts"]["square_tests"]
        return {"integers": len(ns), "inclusive_complete_small_range": [2, 129],
                "additional_ratio_controls": 4, "multiplier_count": 13,
                "raw_positions_per_multiplier": 16, "factored": recovered,
                "scalar_square_tests": scalar_tests, "sieved_square_tests": sieved_tests,
                "checked": "equal factor and inclusive completed-window endpoints; primes sharing filters included"}
    log.run("scalar_sieved_multiplier_factors_and_coverage", scalar_and_sieved)


def resume_checks(log, solve_factor, zero):
    n = 1009*10007
    true_sum = 11016
    # Independent direct unit-pair enumeration, without the compressed engine.
    moduli = (2**10, 3**3, 5**2, 7**2, 11, 13)
    rows = {m: {(a+n*pow(a, -1, m)) % m
                for a in range(1, m) if gcd(a, m) == 1} for m in moduli}

    def possible(s):
        return all(s % m in rows[m] for m in moduli)

    def segmented(low, high, positions, candidates):
        budget = replace(zero, sum_positions=positions, sum_candidates=candidates)
        cursor = low
        total_tested = 0
        iterations = 0
        while cursor is not None:
            result = solve_factor(n, budget=budget, sum_interval=(low, high), next_sum=cursor)
            assert_valid_result(n, result)
            assert result["status"] == "unknown", result
            coverage = result["coverage"]
            first, through = coverage["start_sum"], coverage["checked_through"]
            assert first == cursor, (cursor, coverage)
            assert first-1 <= through <= high, coverage
            expected = sum(possible(s) for s in range(first, through+1))
            tested = result["counts"]["sum_candidates_tested"]
            assert tested == expected, (expected, result)
            assert coverage["positions_covered"] == through-first+1, coverage
            assert coverage["positions_covered"] <= positions, coverage
            assert tested <= candidates, result
            assert result["counts"]["sum_candidates_generated"] <= candidates+1, result
            total_tested += tested
            iterations += 1
            upcoming = result["next_sum"]
            assert upcoming == coverage["next_sum"], result
            if upcoming is None:
                assert through == high and coverage["interval_complete"], coverage
            else:
                assert upcoming == through+1 and upcoming > cursor, coverage
            cursor = upcoming
            assert iterations <= high-low+2, "resume loop failed to make progress"
        expected_total = sum(possible(s) for s in range(low, high+1))
        assert total_tested == expected_total, (total_tested, expected_total)
        return {"interval": [low, high], "raw_position_cap": positions,
                "candidate_cap": candidates, "calls": iterations,
                "tested_survivors": total_tested}

    def resume_prefixes():
        low = ceil_sqrt(4*n)
        records = [segmented(low, low+127, 1, 1),
                   segmented(low, low+255, 17, 2),
                   segmented(low, true_sum-1, 10000, 1),
                   segmented(low, true_sum-1, 64, 2)]
        return {"predicate": "direct unit-pair enumeration", "moduli": list(moduli),
                "segments": records}
    log.run("resume_coverage_matches_independent_local_predicate", resume_prefixes)

    def endpoints():
        budget = replace(zero, sum_positions=257, sum_candidates=2)
        low = ceil_sqrt(4*n)
        cursor = low
        seen = 0
        while True:
            result = solve_factor(n, budget=budget, sum_interval=(low, true_sum), next_sum=cursor)
            assert_valid_result(n, result)
            seen += result["counts"]["sum_candidates_tested"]
            if result["status"] == "factored":
                assert result["factors"] == [10007, 1009], result
                break
            assert result["next_sum"] is not None and result["next_sum"] > cursor, result
            cursor = result["next_sum"]
        assert seen == sum(possible(s) for s in range(low, true_sum+1)), (seen, result)
        for endpoint in (true_sum-1, true_sum, true_sum+1):
            result = solve_factor(n, budget=budget, sum_interval=(endpoint, endpoint))
            assert_valid_result(n, result)
            assert (result["status"] == "factored") == (endpoint == true_sum), result
        result = solve_factor(n, budget=budget, sum_interval=(low, true_sum-1), next_sum=true_sum)
        assert result["status"] == "unknown" and result["counts"]["sum_candidates_tested"] == 0, result
        return {"factor_found_at_inclusive_upper_endpoint": true_sum,
                "survivors_tested_including_endpoint": seen,
                "singleton_endpoints": [true_sum-1, true_sum, true_sum+1],
                "resume_beyond_interval": "no candidates tested"}
    log.run("resume_and_inclusive_endpoints", endpoints)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--skip-heldout", action="store_true",
                        help="quick functional checks only; full artifact requires heldout cases")
    args = parser.parse_args()
    from factor_solver import SolverBudget, solve_factor
    import sympy

    zero = SolverBudget(trial_limit=0, sum_positions=0, sum_candidates=0,
                        pm1_bound=0, pm1_bases=(), rho_steps=0, rho_restarts=0,
                        multiplier_count=0, multiplier_steps=0, hint_candidates=0)
    log = CheckLog()
    initial_sources = source_hashes()
    began = time.perf_counter()
    basic_checks(log, SolverBudget, solve_factor, zero)
    hint_checks(log, solve_factor, zero)
    conventional_checks(log)
    resume_checks(log, solve_factor, zero)
    heldout = None
    if not args.skip_heldout:
        result = log.run("heldout_generated_cohorts", lambda: run_heldout(solve_factor, zero))
        if result["passed"]:
            heldout = result.pop("detail")
            result["detail"] = {"cases": len(heldout["cases"]),
                                "factored": sum(row["status"] == "factored" for row in heldout["cases"]),
                                "unknown": sum(row["status"] == "unknown" for row in heldout["cases"])}
    final_sources = source_hashes()
    def stable_sources():
        assert initial_sources == final_sources, "source files changed during validation"
        return {"unchanged": True}
    log.run("source_files_stable_during_run", stable_sources)
    report = {
        "schema": "factor-solver-checks-v1",
        "passed": all(row["passed"] for row in log.rows),
        "complete_validation": not args.skip_heldout,
        "scope": "generated controls and finite independent oracle checks only; no actual challenge attempts",
        "reference_factors": "outer test harness only; never supplied to heldout solver calls",
        "python": platform.python_version(), "sympy": sympy.__version__,
        "source_sha256": final_sources, "functional_checks": log.rows,
        "heldout": heldout, "total_wall_seconds": time.perf_counter()-began,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    print(f"Wrote {args.output}; passed={report['passed']}", flush=True)
    if not report["passed"]:
        for row in log.rows:
            if not row["passed"]:
                print(row["traceback"], file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

