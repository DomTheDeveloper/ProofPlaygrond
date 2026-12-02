#!/usr/bin/env python3
"""Exhaustive, bounded modular-square checks on supplied small parameters.

Every accepted set is constructed from a directly enumerated square-residue
set. Every positive shift from 1 through the modulus is compared at every
coordinate; comparisons do not stop at the first mismatch. These are finite
consistency checks, not universal proofs, factor recovery, or benchmarks.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
import hashlib
import json
from math import gcd, prod
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
ODD_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
CRT_FACTORIZATIONS = (
    (3 * 5, (3, 5)),
    (3 * 7, (3, 7)),
    (5 * 7, (5, 7)),
    (3 * 11, (3, 11)),
    (5 * 11, (5, 11)),
    (7 * 11, (7, 11)),
    (3 * 5 * 7, (3, 5, 7)),
)
PRIME_POWER_EXAMPLES = ((9, 2, 3), (9, 1, 9))


@dataclass
class Counters:
    cases: int = 0
    primary_square_membership_tests: int = 0
    component_square_membership_tests: int = 0
    positive_shifts_tested: int = 0
    translation_coordinate_comparisons: int = 0
    cardinality_formula_checks: int = 0
    crt_count_product_checks: int = 0
    nonempty_proper_checks: int = 0
    all_accepted_checks: int = 0
    least_period_checks: int = 0
    cases_skipped: int = 0

    def add_case(self, modulus: int, component_moduli: tuple[int, ...] = ()) -> None:
        self.cases += 1
        self.primary_square_membership_tests += modulus
        self.component_square_membership_tests += sum(component_moduli)
        self.positive_shifts_tested += modulus
        self.translation_coordinate_comparisons += modulus * modulus
        self.least_period_checks += 1


def acceptance_table(modulus: int, parameter: int, squares: set[int]) -> tuple[bool, ...]:
    return tuple((x * x - 4 * parameter) % modulus in squares for x in range(modulus))


def all_positive_periods(table: tuple[bool, ...]) -> list[int]:
    modulus = len(table)
    periods = []
    comparisons = 0
    for shift in range(1, modulus + 1):
        is_period = True
        for x in range(modulus):
            comparisons += 1
            if table[(x + shift) % modulus] != table[x]:
                is_period = False
        if is_period:
            periods.append(shift)
    assert comparisons == modulus * modulus
    assert periods and periods[-1] == modulus
    return periods


def check_primes(squares: dict[int, set[int]]) -> dict:
    counters = {"nonzero_K": Counters(), "zero_K": Counters()}
    cases = []
    for p in ODD_PRIMES:
        for k in range(p):
            table = acceptance_table(p, k, squares[p])
            count = sum(table)
            periods = all_positive_periods(table)
            category = "nonzero_K" if k else "zero_K"
            stats = counters[category]
            stats.add_case(p)
            chi = 0 if k == 0 else (1 if k in squares[p] else -1)
            if k:
                expected_count = (p + chi) // 2
                assert 2 * count == p + chi and count == expected_count, (p, k, count, chi)
                assert 0 < count < p, (p, k, count)
                assert periods[0] == p, (p, k, periods)
                stats.cardinality_formula_checks += 1
                stats.nonempty_proper_checks += 1
            else:
                expected_count = p
                assert all(table) and count == p, (p, k, table)
                assert periods[0] == 1, (p, k, periods)
                stats.all_accepted_checks += 1
            cases.append({
                "p": p, "K": k, "category": category,
                "quadratic_character": chi,
                "accepted_cardinality": count,
                "expected_cardinality": expected_count,
                "least_boolean_translation_period": periods[0],
                "all_positive_periods_at_most_modulus": periods,
            })
    assert sum(c.cases for c in counters.values()) == sum(ODD_PRIMES)
    assert sum(c.translation_coordinate_comparisons for c in counters.values()) == sum(
        p ** 3 for p in ODD_PRIMES)
    return {
        "supplied_odd_primes": list(ODD_PRIMES),
        "K_range": "Every integer from 0 through p-1 for each supplied p.",
        "nonzero_claim_checked": "cardinality=(p+chi(K))/2, nonempty/proper, least Boolean period=p",
        "zero_claim_checked": "all coordinates accepted, least Boolean period=1",
        "categories": {key: asdict(value) for key, value in counters.items()},
        "cases": cases,
    }


def check_crt(squares: dict[int, set[int]]) -> dict:
    counters = {"unit_K": Counters(), "nonunit_K": Counters()}
    cases = []
    zero_cases = 0
    for modulus, supplied_primes in CRT_FACTORIZATIONS:
        assert prod(supplied_primes) == modulus
        assert len(set(supplied_primes)) == len(supplied_primes)
        assert all(p in ODD_PRIMES for p in supplied_primes)
        for k in range(modulus):
            table = acceptance_table(modulus, k, squares[modulus])
            count = sum(table)
            component_counts = {
                p: sum(acceptance_table(p, k % p, squares[p])) for p in supplied_primes
            }
            assert count == prod(component_counts.values()), (modulus, k, component_counts, count)
            periods = all_positive_periods(table)
            common_divisor = gcd(k, modulus)
            expected_period = modulus // common_divisor
            assert periods[0] == expected_period, (modulus, k, periods, expected_period)
            category = "unit_K" if common_divisor == 1 else "nonunit_K"
            stats = counters[category]
            stats.add_case(modulus, supplied_primes)
            stats.crt_count_product_checks += 1
            zero_cases += int(k == 0)
            cases.append({
                "modulus": modulus, "K": k, "category": category,
                "supplied_distinct_primes": list(supplied_primes),
                "gcd_K_modulus": common_divisor,
                "accepted_cardinality": count,
                "component_accepted_cardinalities": component_counts,
                "product_of_component_cardinalities": prod(component_counts.values()),
                "least_boolean_translation_period": periods[0],
                "expected_period_checked": expected_period,
                "all_positive_periods_at_most_modulus": periods,
            })
    assert sum(c.cases for c in counters.values()) == sum(m for m, _ in CRT_FACTORIZATIONS)
    assert sum(c.translation_coordinate_comparisons for c in counters.values()) == sum(
        m ** 3 for m, _ in CRT_FACTORIZATIONS)
    return {
        "supplied_squarefree_moduli_and_prime_lists": [
            {"modulus": m, "primes": list(ps)} for m, ps in CRT_FACTORIZATIONS
        ],
        "K_range": "Every integer from 0 through modulus-1 for each supplied modulus.",
        "count_claim_checked": "Direct accepted cardinality equals the product of direct component cardinalities.",
        "unit_period_claim_checked": "gcd(K,modulus)=1 implies least Boolean period=modulus.",
        "nonunit_period_pattern_checked": "least Boolean period=modulus/gcd(K,modulus)",
        "nonunit_pattern_status": "Observed finite pattern in the supplied cases; this checker does not establish a universal theorem.",
        "nonunit_zero_K_cases": zero_cases,
        "nonunit_nonzero_K_cases": counters["nonunit_K"].cases - zero_cases,
        "categories": {key: asdict(value) for key, value in counters.items()},
        "cases": cases,
    }


def check_prime_powers(squares: dict[int, set[int]]) -> dict:
    stats = Counters()
    cases = []
    for modulus, k, expected_period in PRIME_POWER_EXAMPLES:
        table = acceptance_table(modulus, k, squares[modulus])
        periods = all_positive_periods(table)
        assert gcd(k, modulus) == 1
        assert periods[0] == expected_period, (modulus, k, periods)
        stats.add_case(modulus)
        cases.append({
            "modulus": modulus, "K": k, "gcd_K_modulus": gcd(k, modulus),
            "square_residues": sorted(squares[modulus]),
            "accepted_residues": [x for x, accepted in enumerate(table) if accepted],
            "accepted_cardinality": sum(table),
            "least_boolean_translation_period": periods[0],
            "all_positive_periods_at_most_modulus": periods,
        })
    assert cases[0]["accepted_residues"] == [0, 3, 6]
    assert cases[1]["accepted_residues"] == [2, 7]
    return {
        "scope": "Two supplied unit-parameter examples modulo 9 only.",
        "counterexample": "modulus=9, K=2 is a unit but has least Boolean period=3, so the squarefree full-period result cannot be extended to all odd moduli.",
        "comparison_example": "modulus=9, K=1 has least Boolean period=9.",
        "counters": asdict(stats),
        "cases": cases,
    }


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run without -O: these bounded checks require Python assertions.")
    required_moduli = sorted(set(ODD_PRIMES) | {m for m, _ in CRT_FACTORIZATIONS} | {9})
    squares = {m: {x * x % m for x in range(m)} for m in required_moduli}
    prime_result = check_primes(squares)
    crt_result = check_crt(squares)
    power_result = check_prime_powers(squares)
    category_rows = [
        ("Prime, nonzero K", prime_result["categories"]["nonzero_K"]),
        ("Prime, zero K", prime_result["categories"]["zero_K"]),
        ("Squarefree CRT, unit K", crt_result["categories"]["unit_K"]),
        ("Squarefree CRT, nonunit K", crt_result["categories"]["nonunit_K"]),
        ("Prime-power examples", power_result["counters"]),
    ]
    totals = {field: sum(row[field] for _, row in category_rows) for field in asdict(Counters())}
    source_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result = {
        "status": "passed",
        "scope": "Pure finite modular-square mathematics on supplied small moduli and complete stated residue ranges; no factor recovery, timing, or cryptographic-size runs.",
        "proof_status": "Independent bounded consistency checks. A passed finite check is not a universal proof.",
        "randomness": "None.",
        "python_version": sys.version.split()[0],
        "checker_source": "bounded_checks.py",
        "checker_sha256": source_hash,
        "period_definition": "The least positive h with acceptance[(x+h) mod m]=acceptance[x] for every x=0,...,m-1.",
        "period_search_bounds": "Every h=1,...,m, and every x=0,...,m-1; no early termination after a mismatch or a discovered period.",
        "counter_semantics": {
            "primary_square_membership_tests": "One discriminant-membership test per coordinate of each main modulus/K case.",
            "component_square_membership_tests": "One discriminant-membership test per coordinate of each supplied prime component in a CRT case; component tables are recomputed per case.",
            "translation_coordinate_comparisons": "Boolean table-entry equality comparisons, not new square-predicate evaluations or a bit-operation/runtime model.",
            "case_categories": "The five categories are disjoint modulus/K inputs. Repeated prime component tables are counted separately as component membership tests, not as additional cases.",
        },
        "square_residue_generation": {
            "method": "Directly enumerate x*x mod modulus for every x=0,...,modulus-1, once per distinct supplied modulus.",
            "moduli": required_moduli,
            "coordinate_inputs": sum(required_moduli),
            "sets": {m: sorted(values) for m, values in squares.items()},
        },
        "prime_fields": prime_result,
        "squarefree_crt": crt_result,
        "prime_power_boundary": power_result,
        "totals": totals,
        "skipped_ranges": {
            "within_supplied_parameter_ranges": [],
            "other_prime_moduli": "All primes outside the supplied list, including 2, are untested.",
            "other_squarefree_moduli": "The CRT category covers only the seven supplied composite squarefree moduli; other composite squarefree moduli are untested.",
            "other_prime_power_cases": "Modulo 9, K in {0,3,4,5,6,7,8} is untested here; all other prime powers with exponent at least two are untested.",
            "larger_parameters": "No parameters beyond the explicitly listed moduli and residue ranges are tested.",
        },
    }
    lines = [
        "$ python3 bounded_checks.py",
        "PASS: bounded modular-square cardinality and Boolean translation-period checks",
        "All periods use complete coordinate comparisons for every shift from 1 through the modulus.",
    ]
    for label, row in category_rows:
        lines.append(
            f"{label}: {row['cases']} cases; {row['positive_shifts_tested']} positive shifts; "
            f"{row['translation_coordinate_comparisons']} coordinate comparisons."
        )
    lines.extend([
        f"Total: {totals['cases']} cases; {totals['positive_shifts_tested']} shifts; {totals['translation_coordinate_comparisons']} coordinate comparisons.",
        f"Square-membership tests: {totals['primary_square_membership_tests']} primary; {totals['component_square_membership_tests']} CRT component.",
        f"Direct square-residue generation: {sum(required_moduli)} coordinates across {len(required_moduli)} supplied moduli.",
        f"Prime cardinality/nonempty-proper checks: {totals['cardinality_formula_checks']}/{totals['nonempty_proper_checks']}; CRT count-product checks: {totals['crt_count_product_checks']}.",
        "Squarefree nonunit period m/gcd(K,m): observed finite pattern only.",
        "Modulo 9, K=2: accepted residues [0,3,6], least period 3; K=1: accepted residues [2,7], least period 9.",
        "No skipped inputs within the stated ranges. Other ranges are explicitly untested in the JSON receipt.",
        "No factor recovery, timing, or cryptographic-size runs.",
        f"Python: {sys.version.split()[0]}",
        f"Checker SHA-256: {source_hash}",
    ])
    transcript = "\n".join(lines) + "\n"
    receipts = HERE / "receipts"
    receipts.mkdir(exist_ok=True)
    (receipts / "bounded-checks.json").write_text(json.dumps(result, indent=2) + "\n")
    (receipts / "bounded-output.txt").write_text(transcript)
    print(transcript, end="")


if __name__ == "__main__":
    main()
