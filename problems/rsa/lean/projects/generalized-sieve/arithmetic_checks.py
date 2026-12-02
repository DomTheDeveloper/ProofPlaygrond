#!/usr/bin/env python3
"""Bounded integer consistency checks, not factoring or recovery code.

All coordinates, coefficient products, and coprime pairs are supplied small
parameters. The checks exercise exact identities by independent finite
enumeration. They do not replace universal Lean proofs, establish asymptotic
bounds, or measure computational performance.
"""

from __future__ import annotations

from collections import Counter
import hashlib
import itertools
import json
from math import gcd, isqrt
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent


def quadratic(a, b, c, x):
    return a * x * x + b * x + c


def is_square(value):
    return value >= 0 and isqrt(value) ** 2 == value


def check_quadratic_periods():
    cases = residue_comparisons = periods = 0
    for a, b, c, modulus, shift in itertools.product(
        range(-3, 4), range(-3, 4), range(-2, 3), range(1, 17), range(-20, 21)
    ):
        # Materialize every residue comparison: do not stop at the first failure.
        equalities = [
            quadratic(a, b, c, x + shift) % modulus == quadratic(a, b, c, x) % modulus
            for x in range(modulus)
        ]
        actual = all(equalities)
        criterion = (2 * a * shift) % modulus == 0 and (
            a * shift * shift + b * shift) % modulus == 0
        assert actual == criterion
        residue_comparisons += len(equalities)
        periods += int(actual)
        cases += 1
    assert cases == 160720 and residue_comparisons == 1366120
    return {
        "parameter_cases_tested": cases,
        "full_residue_comparisons": residue_comparisons,
        "period_cases": periods,
        "nonperiod_cases": cases - periods,
        "cases_skipped": 0,
        "bounds": {"A_inclusive": [-3, 3], "B_inclusive": [-3, 3],
                   "C_inclusive": [-2, 2], "modulus_inclusive": [1, 16],
                   "shift_inclusive": [-20, 20], "x": "every integer from 0 through modulus-1"},
        "criterion": "modulus divides 2*A*shift and A*shift^2+B*shift",
        "modulus_scope": "Only positive moduli are checked by this Python enumeration.",
    }


def raw_discriminant_period(constant, modulus, shift):
    return all([
        ((x + shift) ** 2 - 4 * constant) % modulus == (x * x - 4 * constant) % modulus
        for x in range(modulus)
    ])


def check_least_raw_periods():
    cases = shifts_tested = residue_comparisons = 0
    modulus_classes = Counter()
    for modulus in range(1, 81):
        for constant in range(9):
            periods = [h for h in range(1, modulus + 1)
                       if raw_discriminant_period(constant, modulus, h)]
            assert periods
            expected = modulus // 2 if modulus % 4 == 0 else modulus
            assert min(periods) == expected
            shifts_tested += modulus
            residue_comparisons += modulus * modulus
            modulus_classes["odd" if modulus % 2 else
                            "divisible_by_four" if modulus % 4 == 0 else "two_mod_four"] += 1
            cases += 1
    assert cases == 720 and shifts_tested == 29160 and residue_comparisons == 1564920

    constant, modulus = 1, 4
    raw = tuple((x * x - 4 * constant) % modulus for x in range(modulus))
    square_residues = {root * root % modulus for root in range(modulus)}
    acceptance = tuple(value in square_residues for value in raw)
    raw_periods = [h for h in range(1, modulus + 1)
                   if all(raw[(x + h) % modulus] == raw[x] for x in range(modulus))]
    acceptance_periods = [h for h in range(1, modulus + 1)
                          if all(acceptance[(x + h) % modulus] == acceptance[x]
                                 for x in range(modulus))]
    assert min(raw_periods) == 2 and min(acceptance_periods) == 1
    assert acceptance == (True, True, True, True)
    return {
        "modulus_constant_cases_tested": cases,
        "positive_shifts_tested": shifts_tested,
        "full_residue_comparisons": residue_comparisons,
        "cases_skipped": 0,
        "modulus_class_counts": dict(modulus_classes),
        "bounds": {"modulus_inclusive": [1, 80], "K_inclusive": [0, 8],
                   "shift": "every integer from 1 through modulus", "x": "0 through modulus-1"},
        "expected_least_raw_period": "modulus/2 when 4 divides modulus; modulus otherwise",
        "two_mod_four_status": "The separate Lean statements discriminant_twice_odd_period_iff and discriminant_least_period cover this case; this script supplies only finite consistency checks.",
        "raw_vs_boolean_example": {
            "K": constant, "modulus": modulus, "raw_residues": raw,
            "square_residues": sorted(square_residues), "square_residue_acceptance": acceptance,
            "least_raw_period": min(raw_periods),
            "least_boolean_square_residue_period": min(acceptance_periods),
        },
    }


def row_coordinate(p, q, row):
    a, b = row
    return a * q + b * p


def check_coordinate_collisions():
    # Enumerate the explicitly bounded coefficient rows, not unknown input factors.
    rows_by_product = {}
    divisor_trials = valid_rows = nondivisor_positions = 0
    for product in range(1, 121):
        rows = []
        for a in range(1, product + 1):
            divisor_trials += 1
            if product % a:
                nondivisor_positions += 1
                continue
            row = (a, product // a)
            assert row[0] > 0 and row[1] > 0 and row[0] * row[1] == product
            rows.append(row)
            valid_rows += 1
        rows_by_product[product] = tuple(rows)

    supplied_pairs = eligible_pairs = skipped_pairs = row_sets = comparisons = collisions = 0
    single_row_sets = 0
    for p, q in itertools.product(range(2, 17), repeat=2):
        supplied_pairs += 1
        if gcd(p, q) != 1:
            skipped_pairs += 1
            continue
        eligible_pairs += 1
        for product, rows in rows_by_product.items():
            values = tuple(row_coordinate(p, q, row) for row in rows)
            assert max(Counter(values).values()) <= 2
            row_sets += 1
            single_row_sets += int(len(rows) == 1)
            for left, right in itertools.combinations(rows, 2):
                comparisons += 1
                a, b = left
                c, d = right
                assert a != c
                if row_coordinate(p, q, left) != row_coordinate(p, q, right):
                    continue
                collisions += 1
                assert product % (p * q) == 0 and product >= 2 * p * q
                assert a % p == 0 and b % q == 0 and c % p == 0 and d % q == 0
                k, ell = a // p, b // q
                assert k > 0 and ell > 0 and k != ell
                assert (a, b, c, d) == (p * k, q * ell, p * ell, q * k)
                assert product == p * q * k * ell
    assert (supplied_pairs, eligible_pairs, skipped_pairs, row_sets) == (225, 128, 97, 15360)
    assert valid_rows + nondivisor_positions == divisor_trials == 7260

    example_rows = ((2, 6), (4, 3))
    assert all(a * b == 12 for a, b in example_rows)
    example_coordinates = tuple(row_coordinate(2, 3, row) for row in example_rows)
    assert example_coordinates == (18, 18)
    distinct_rows = rows_by_product[6]
    distinct_coordinates = tuple(row_coordinate(3, 5, row) for row in distinct_rows)
    assert distinct_rows == ((1, 6), (2, 3), (3, 2), (6, 1))
    assert distinct_coordinates == (23, 19, 21, 33)
    return {
        "supplied_ordered_pairs_considered": supplied_pairs,
        "coprime_pairs_tested": eligible_pairs,
        "noncoprime_pairs_skipped": skipped_pairs,
        "coefficient_row_divisibility_trials": divisor_trials,
        "valid_positive_rows_across_products": valid_rows,
        "nondivisor_positions_skipped": nondivisor_positions,
        "pair_product_row_sets_tested": row_sets,
        "row_sets_with_no_distinct_pair": single_row_sets,
        "unordered_distinct_row_pairs_compared": comparisons,
        "collision_pairs_checked": collisions,
        "noncollision_pairs_compared": comparisons - collisions,
        "fibre_size_bound_cases": row_sets,
        "bounds": {"supplied_p_inclusive": [2, 16], "supplied_q_inclusive": [2, 16],
                   "M_inclusive": [1, 120], "a": "1 through M, retaining a only when it divides M",
                   "rows": "(a, M/a), with both entries positive", "pair_selection": "all unordered distinct row pairs"},
        "input_scope": "p and q are supplied parameters. No unknown-coordinate recovery is attempted or output.",
        "sharp_collision_example": {"supplied_p": 2, "supplied_q": 3, "M": 12,
                                    "rows": example_rows, "coordinates": example_coordinates},
        "distinct_coordinate_example": {"supplied_p": 3, "supplied_q": 5, "M": 6,
                                        "rows": distinct_rows, "coordinates": distinct_coordinates},
    }


def check_exact_square_support():
    cases = accepted = negative_discriminants = isqrt_calls = endpoint_cases = 0
    for constant in range(1, 121):
        bound = 2 * constant + 10
        for coordinate in range(-bound, bound + 1):
            discriminant = coordinate * coordinate - 4 * constant
            square = is_square(discriminant)
            if discriminant < 0:
                negative_discriminants += 1
            else:
                isqrt_calls += 1
            if square:
                assert abs(coordinate) <= constant + 1
                accepted += 1
            cases += 1
        endpoint = constant + 1
        assert endpoint * endpoint - 4 * constant == (constant - 1) ** 2
        assert is_square(endpoint * endpoint - 4 * constant)
        endpoint_cases += 1
    assert cases == 31560 and negative_discriminants + isqrt_calls == cases
    zero_coordinates = tuple(range(-250, 251))
    assert all(is_square(s * s) for s in zero_coordinates)

    witness_cases = 0
    for constant, shift in itertools.product(range(1, 61), range(1, 21)):
        start = constant + 1
        end = start + (constant + 1) * shift
        assert is_square(start * start - 4 * constant)
        assert not is_square(end * end - 4 * constant)
        assert end - start == (constant + 1) * shift
        witness_cases += 1
    assert witness_cases == 1200
    return {
        "positive_K_coordinate_cases_tested": cases,
        "accepted_cases": accepted,
        "rejected_cases": cases - accepted,
        "negative_discriminants_rejected_without_isqrt": negative_discriminants,
        "nonnegative_discriminants_checked_by_isqrt": isqrt_calls,
        "positive_endpoint_identity_cases": endpoint_cases,
        "zero_K_cases_all_accepted": len(zero_coordinates),
        "cases_skipped": 0,
        "support_bounds": {"K_inclusive": [1, 120], "coordinate": "all integers with |s| <= 2*K+10",
                           "maximum_absolute_coordinate": 250,
                           "zero_K_coordinate_inclusive": [-250, 250]},
        "checked_support_implication": "Integer square s^2-4*K implies |s|<=K+1 within the stated samples.",
        "positive_shift_endpoint_pairs_tested": witness_cases,
        "shift_witness_bounds": {"K_inclusive": [1, 60], "positive_shift_inclusive": [1, 20],
                                 "start": "K+1", "end": "start+(K+1)*shift", "maximum_end": 1281},
        "witness_scope": "These specified finite endpoint pairs are consistency checks; the script does not prove universal nonperiodicity.",
    }


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: these consistency checks require Python assertions.")
    result = {
        "status": "passed",
        "scope": "Small supplied integer parameters and generic identities; not a factoring benchmark, recovery program, or timing experiment.",
        "proof_status": "Bounded independent checks; universal claims require the separate Lean proofs.",
        "randomness": "None. Every stated finite parameter range is exhaustively checked.",
        "python_version": sys.version.split()[0],
        "quadratic_translation_criterion": check_quadratic_periods(),
        "least_raw_discriminant_periods": check_least_raw_periods(),
        "shared_coordinate_collisions": check_coordinate_collisions(),
        "exact_square_support": check_exact_square_support(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    rendered = json.dumps(result, indent=2) + "\n"
    receipts = HERE / "receipts"
    receipts.mkdir(exist_ok=True)
    (receipts / "arithmetic-checks.json").write_text(rendered)
    (receipts / "arithmetic-output.txt").write_text(
        "$ python3 projects/generalized-sieve/arithmetic_checks.py\n" + rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
