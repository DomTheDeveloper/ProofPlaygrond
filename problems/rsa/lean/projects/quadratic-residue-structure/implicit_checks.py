#!/usr/bin/env python3
"""Fixed finite exact checks for implicit affine certificates and coverage.

This program accepts no arguments or target input. It checks predetermined
small arithmetic examples and self-generated products of supplied small
primes. It does not construct a factoring algorithm or measure running time.

Full and clipped distinct-image cardinality, endpoint interpolation, phase
rigidity, and the geometric coverage bound have Lean proofs in the accompanying
modules. The Euclidean floor-sum implementation and its runtime analysis have
NOT been formalized in Lean; their finite checks remain separate evidence.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
SUPPLIED_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


class Checks:
    """Count every explicit test, including when Python is run with -O."""

    def __init__(self) -> None:
        self.counts: Counter[str] = Counter()

    def require(self, condition: bool, label: str) -> None:
        self.counts[label] += 1
        if not condition:
            raise AssertionError(f"Failed explicit check: {label}")


def linear_floor_sum(n: int, modulus: int, slope: int, offset: int) -> int:
    """Sum floor((slope*i+offset)/modulus), 0 <= i < n, by Euclidean descent.

    Signed slope and offset are first reduced using Python's exact divmod.
    This executable recurrence is NOT Lean formalized.
    """
    if n < 0 or modulus <= 0:
        raise ValueError("The count must be nonnegative and the modulus positive.")
    answer = 0
    while True:
        quotient, slope = divmod(slope, modulus)
        answer += quotient * n * (n - 1) // 2
        quotient, offset = divmod(offset, modulus)
        answer += quotient * n
        top = slope * n + offset
        if top < modulus:
            return answer
        n, offset = divmod(top, modulus)
        modulus, slope = slope, modulus


def lattice_count(u: int, h: int, R: int, L: int, T: int) -> int:
    """V(R,L,T) counts pairs with 0<=r<=R, 0<=j<=L, u*r+h*j<=T.

    A negative dimension gives zero. Full rows are counted directly; partial
    rows use linear_floor_sum. This implementation is NOT Lean formalized.
    """
    if u < 0 or h <= 0:
        raise ValueError("The row step must be nonnegative and column step positive.")
    if R < 0 or L < 0 or T < 0:
        return 0
    if u == 0:
        return (R + 1) * (min(L, T // h) + 1)
    last_nonempty_row = min(R, T // u)
    full_rows = max(0, min(last_nonempty_row, (T - h * L) // u) + 1)
    partial_rows = last_nonempty_row + 1 - full_rows
    return (full_rows * (L + 1) + partial_rows
            + linear_floor_sum(partial_rows, h, -u, T - u * full_rows))


def image_count(u: int, h: int, R: int, L: int) -> int:
    """Gcd-normalized closed formula for the distinct affine image size."""
    common = gcd(u, h)
    U, H = u // common, h // common
    return ((R + 1) * (L + 1)
            - max(0, R + 1 - H) * max(0, L + 1 - U))


def clipped_image_count(u: int, h: int, R: int, L: int, T: int) -> int:
    """Evaluate the proved count identity using the unformalized recurrence."""
    common = gcd(u, h)
    U, H = u // common, h // common
    return (lattice_count(u, h, R, L, T)
            - lattice_count(u, h, R - H, L - U, T - h * U))


def check_floor_sum(checks: Checks) -> dict:
    cases = 0
    for n in range(9):
        for modulus in range(1, 9):
            for slope in range(-8, 9):
                for offset in range(-8, 9):
                    expected = sum((slope * i + offset) // modulus for i in range(n))
                    checks.require(linear_floor_sum(n, modulus, slope, offset) == expected,
                                   "floor_sum_against_direct_sum")
                    cases += 1
    return {
        "n_range": [0, 8], "modulus_range": [1, 8],
        "slope_range": [-8, 8], "offset_range": [-8, 8],
        "cases": cases,
        "formal_status": "Euclidean recurrence NOT Lean formalized; exact bounded Python checks only.",
    }


def check_image_counts(checks: Checks) -> dict:
    rectangles = clipped_cases = translated_cases = 0
    for u in range(1, 9):
        for h in range(1, 9):
            common = gcd(u, h)
            U, H = u // common, h // common
            for R in range(9):
                for L in range(9):
                    rectangles += 1
                    pairs = [(r, j) for r in range(R + 1) for j in range(L + 1)]
                    values = {u * r + h * j for r, j in pairs}
                    canonical = [(r, j) for r, j in pairs if r < H or j + U > L]
                    canonical_values = [u * r + h * j for r, j in canonical]
                    expected = image_count(u, h, R, L)
                    checks.require(len(values) == expected, "image_formula")
                    checks.require(len(canonical) == expected, "canonical_cardinality")
                    checks.require(len(set(canonical_values)) == len(canonical_values),
                                   "canonical_injectivity")
                    checks.require(set(canonical_values) == values, "canonical_image_equality")
                    for origin in (0, 7, 31):
                        translated = {origin + u * r + h * j for r, j in pairs}
                        checks.require(translated == {origin + value for value in values},
                                       "translated_image_equality")
                        checks.require(len(translated) == expected, "translation_invariant_count")
                        translated_cases += 1
                    maximum = u * R + h * L
                    thresholds = (-1, 0, 1, maximum // 2, maximum - 1, maximum, maximum + 1)
                    for T in thresholds:
                        clipped_cases += 1
                        clipped_pairs = [(r, j) for r, j in pairs if u * r + h * j <= T]
                        clipped_values = {u * r + h * j for r, j in clipped_pairs}
                        clipped_canonical = [(r, j) for r, j in canonical
                                             if u * r + h * j <= T]
                        checks.require(lattice_count(u, h, R, L, T) == len(clipped_pairs),
                                       "lattice_count_against_direct_pairs")
                        checks.require(clipped_image_count(u, h, R, L, T) == len(clipped_values),
                                       "clipped_formula_against_distinct_set")
                        checks.require(len(clipped_canonical) == len(clipped_values),
                                       "clipped_canonical_count")
                        checks.require({7 + u * r + h * j for r, j in pairs
                                        if 7 + u * r + h * j <= 7 + T}
                                       == {7 + value for value in clipped_values},
                                       "clipped_translation_invariance")
    negative_dimension_cases = 0
    for u, h in ((1, 1), (2, 3), (0, 2)):
        for R, L in ((-1, 3), (3, -1), (-1, -1), (-5, 0), (0, -5)):
            for T in (-1, 0, 19):
                checks.require(lattice_count(u, h, R, L, T) == 0,
                               "negative_dimension_zero")
                negative_dimension_cases += 1
    wrong = 9 - max(0, 3 - 2) * max(0, 3 - 2)
    control_values = {2 * r + 2 * j for r in range(3) for j in range(3)}
    checks.require(len(control_values) == 5, "nonprimitive_control_distinct_five")
    checks.require(image_count(2, 2, 2, 2) == 5, "nonprimitive_control_normalized")
    checks.require((2 + 1) * (2 + 1) == 9, "nonprimitive_control_nine_pairs")
    checks.require(wrong == 8 and wrong != len(control_values),
                   "nonprimitive_control_rejects_unnormalized_eight")
    clipped_example_values = {2 * r + 3 * j for r in range(6) for j in range(6)
                              if 2 * r + 3 * j <= 19}
    full_lattice = lattice_count(2, 3, 5, 5, 19)
    removed_lattice = lattice_count(2, 3, 2, 3, 13)
    checks.require(full_lattice == 31, "clipped_example_thirty_one_pairs")
    checks.require(removed_lattice == 12, "clipped_example_twelve_removed")
    checks.require(clipped_image_count(2, 3, 5, 5, 19) == len(clipped_example_values) == 19,
                   "clipped_example_nineteen_distinct")
    return {
        "u_and_h_ranges": [1, 8], "R_and_L_ranges": [0, 8],
        "rectangles": rectangles, "translation_offsets": [0, 7, 31],
        "translated_rectangles": translated_cases,
        "clipped_cases": clipped_cases,
        "thresholds_per_rectangle": 7,
        "threshold_expressions": ["-1", "0", "1", "(u*R+h*L)//2",
                                  "u*R+h*L-1", "u*R+h*L", "u*R+h*L+1"],
        "threshold_note": "Seven cases are retained even when threshold expressions coincide.",
        "negative_dimension_cases": negative_dimension_cases,
        "canonical_rule": "r < H or j + U > L, where g=gcd(u,h), H=h/g, U=u/g.",
        "image_formula": "(R+1)*(L+1)-max(0,R+1-H)*max(0,L+1-U)",
        "image_formal_status": "Universally proved in ImplicitCoverageCount.lean.",
        "clipped_formula": "V(R,L,T)-V(R-H,L-U,T-h*U)",
        "clipped_formal_status": "The gcd-normalized clipped identity is proved by affineRectangleImage_filter_card. The Euclidean evaluator and its runtime are NOT Lean formalized.",
        "nonprimitive_negative_control": {
            "u": 2, "h": 2, "R": 2, "L": 2,
            "distinct_values": sorted(control_values), "correct_distinct_count": 5,
            "index_pairs": 9, "wrong_unnormalized_count": wrong,
        },
        "clipped_nineteen_example": {
            "u": 2, "h": 3, "R": 5, "L": 5, "T": 19,
            "lattice_pairs": full_lattice, "removed_noncanonical_pairs": removed_lattice,
            "distinct_count": len(clipped_example_values),
            "distinct_values": sorted(clipped_example_values),
        },
    }


def rational_block_accepted(N: int, a: int, h: int, A: int, B: int, L: int) -> bool:
    """Independent exact rational-vertex check of the supplied block data."""
    if min(N, a, h, B, L) <= 0:
        return False
    if not (N < (A + 1) * a and N < (A - B * L + 1) * (a + h * L)):
        return False
    vertex_maximum = Fraction(A * a) + Fraction((A * h - B * a) ** 2, 4 * B * h)
    return vertex_maximum <= N - 1


def check_family(checks: Checks, N: int, a: int, h: int, A: int, B: int,
                 L: int, u: int, v: int, R: int) -> dict:
    """Verify every represented row and position in one accepted small family."""
    checks.require(u >= 0 and v >= 0 and R > 0, "family_scalar_sign_conditions")
    K = 4 * B * h * (N - 1)
    positions = []
    rows = []
    for r in range(R + 1):
        origin, quotient = a + u * r, A - v * r
        checks.require(rational_block_accepted(N, origin, h, quotient, B, L),
                       "intermediate_row_rational_certificate")
        weighted = quotient * h + B * origin
        checks.require(weighted >= 0, "phase_strip_nonnegative")
        checks.require(weighted * weighted <= K, "phase_strip_lower_square")
        checks.require(K < (weighted + h) * (weighted + h), "phase_strip_upper_square")
        row_values = []
        for j in range(L + 1):
            denominator, expected = origin + h * j, quotient - B * j
            checks.require(denominator > 0, "represented_denominator_positive")
            checks.require(N // denominator == expected, "paired_current_quotient")
            checks.require((N - 1) // denominator == expected, "paired_previous_quotient")
            checks.require(N % denominator != 0, "represented_nondivisibility")
            positions.append(denominator)
            row_values.append(denominator)
        rows.append(row_values)
    distinct = set(positions)
    indexed_boundary = sum(N // d - (N - 1) // d for d in positions)
    distinct_boundary = sum(N // d - (N - 1) // d for d in distinct)
    checks.require(indexed_boundary == 0, "indexed_boundary_zero")
    checks.require(distinct_boundary == 0, "distinct_boundary_zero")
    slope = B * u - h * v
    checks.require(abs(slope * R) < h, "family_phase_drift_bound")
    checks.require(len(distinct) == image_count(u, h, R, L), "family_normalized_image_count")
    common = gcd(u, h)
    U, H = u // common, h // common
    canonical_values = [a + u * r + h * j for r in range(R + 1) for j in range(L + 1)
                        if r < H or j + U > L]
    checks.require(set(canonical_values) == distinct, "family_canonical_image_equality")
    checks.require(len(canonical_values) == len(distinct), "family_canonical_injectivity")
    if slope != 0:
        checks.require(R < h, "nonflat_family_row_length_bound")
        checks.require(len(distinct) == len(positions), "nonflat_family_injectivity")
    adjacent = u == h * (L + 1)
    if adjacent:
        checks.require(v == B * (L + 1), "adjacent_family_forced_quotient_step")
        checks.require(rational_block_accepted(N, a, h, A, B, (L + 1) * R + L),
                       "adjacent_family_single_block")
    below_positions = sum(d * d <= N for d in positions)
    below_distinct = sum(d * d <= N for d in distinct)
    return {
        "accepted_families": 1,
        "nonflat_families": int(slope != 0), "flat_families": int(slope == 0),
        "adjacent_families": int(adjacent), "row_certificates_verified": R + 1,
        "positions_with_multiplicity": len(positions),
        "distinct_denominators_summed_over_families": len(distinct),
        "positions_below_square_root_with_multiplicity": below_positions,
        "distinct_denominators_below_square_root_summed_over_families": below_distinct,
        "families_with_all_positions_below_square_root": int(below_positions == len(positions)),
        "families_with_any_positions_below_square_root": int(below_positions > 0),
        "nonflat_positions_with_multiplicity": len(positions) if slope != 0 else 0,
        "nonflat_families_with_all_positions_below_square_root":
            int(slope != 0 and below_positions == len(positions)),
        "rows": rows,
        "distinct_denominators": sorted(distinct),
        "weighted_slope": slope,
        "indexed_boundary": indexed_boundary, "distinct_boundary": distinct_boundary,
    }


FAMILY_STAT_KEYS = (
    "accepted_families", "nonflat_families", "flat_families", "adjacent_families",
    "row_certificates_verified", "positions_with_multiplicity",
    "distinct_denominators_summed_over_families",
    "positions_below_square_root_with_multiplicity",
    "distinct_denominators_below_square_root_summed_over_families",
    "families_with_all_positions_below_square_root",
    "families_with_any_positions_below_square_root",
    "nonflat_positions_with_multiplicity",
    "nonflat_families_with_all_positions_below_square_root",
)


def empty_family_stats() -> dict:
    return {key: 0 for key in (
        "initial_block_candidates", "initial_blocks_accepted",
        "initial_blocks_all_below_square_root", "endpoint_family_candidates", *FAMILY_STAT_KEYS)}


def check_endpoint_families(checks: Checks) -> dict:
    prime_pairs = list(combinations(SUPPLIED_PRIMES, 2))
    prime_products = {p * q for p, q in prime_pairs}
    checks.require(len(prime_pairs) == 55, "generated_prime_pair_count")
    checks.require(len(prime_products) == 55, "generated_products_distinct")
    checks.require(max(prime_products) == 899, "generated_products_maximum")
    targets = sorted(set(range(2, 257)) | prime_products)
    all_stats, product_stats = empty_family_stats(), empty_family_stats()
    accepted_targets, accepted_product_targets = set(), set()
    for N in targets:
        destinations = [all_stats, product_stats] if N in prime_products else [all_stats]
        for a in range(2, 21):
            A = N // a
            for h in range(1, 4):
                for B in range(1, 5):
                    for L in range(1, 3):
                        for stats in destinations:
                            stats["initial_block_candidates"] += 1
                        if not rational_block_accepted(N, a, h, A, B, L):
                            continue
                        for stats in destinations:
                            stats["initial_blocks_accepted"] += 1
                            stats["initial_blocks_all_below_square_root"] += (a + h * L) ** 2 <= N
                        for u in range(1, 4):
                            for v in range(1, 7):
                                for R in range(1, 4):
                                    for stats in destinations:
                                        stats["endpoint_family_candidates"] += 1
                                    if not rational_block_accepted(N, a + u * R, h, A - v * R, B, L):
                                        continue
                                    observed = check_family(checks, N, a, h, A, B, L, u, v, R)
                                    for stats in destinations:
                                        for key in FAMILY_STAT_KEYS:
                                            stats[key] += observed[key]
                                    accepted_targets.add(N)
                                    if N in prime_products:
                                        accepted_product_targets.add(N)
    controls = []
    for name, parameters in (
        ("nonflat_692", (692, 21, 3, 32, 4, 1, 1, 1, 2)),
        ("repeated_rows_247", (247, 10, 1, 24, 2, 2, 0, 0, 3)),
    ):
        observed = check_family(checks, *parameters)
        controls.append({"name": name, "parameters_N_a_h_A_B_L_u_v_R": list(parameters),
                         **observed})
    checks.require(controls[0]["nonflat_families"] == 1
                   and controls[0]["positions_with_multiplicity"] == 6
                   and len(controls[0]["distinct_denominators"]) == 6,
                   "nonflat_example_six_distinct_positions")
    checks.require(controls[1]["positions_with_multiplicity"] == 12
                   and len(controls[1]["distinct_denominators"]) == 3,
                   "repeated_row_control_twelve_pairs_three_distinct")
    checks.require(rational_block_accepted(19, 4, 2, 4, 1, 1),
                   "clipped_step_counterexample_certificate")
    clipped_control = [d for d in (4, 6) if d * d <= 19]
    checks.require(clipped_control == [4], "clipped_step_counterexample_points")
    checks.require(2 > 1 and 2 == 2 * 1, "clipped_step_counterexample_twice_drop")
    return {
        "target_definition": "Union of every integer 2..256 and all products p*q with distinct supplied p<q<32.",
        "target_count": len(targets), "targets": targets,
        "supplied_primes": list(SUPPLIED_PRIMES),
        "generated_prime_products": sorted(prime_products),
        "generated_prime_product_count": len(prime_products),
        "generated_prime_product_maximum": max(prime_products),
        "initial_ranges": {"a": [2, 20], "h": [1, 3], "B": [1, 4], "L": [1, 2],
                           "A": "N//a"},
        "family_ranges": {"u": [1, 3], "v": [1, 6], "R": [1, 3]},
        "acceptance": "Exact Fraction vertex Aa+(Ah-Ba)^2/(4Bh)<=N-1 and the two strict upper endpoints.",
        "all_target_statistics": all_stats,
        "generated_prime_product_target_statistics": product_stats,
        "targets_with_accepted_endpoint_families": sorted(accepted_targets),
        "generated_product_targets_with_accepted_endpoint_families": sorted(accepted_product_targets),
        "below_square_root_test": "d*d <= N, using exact integer squares only.",
        "multiplicity_note": "Position totals retain repeated indices and repeated denominators across different accepted families; distinct totals deduplicate only within each family.",
        "controls_excluded_from_batch_statistics": controls,
        "clipped_step_counterexample": {
            "parameters_N_a_h_A_B_L": [19, 4, 2, 4, 1, 1],
            "represented_denominators": [4, 6], "below_root": clipped_control,
            "step": 2, "drop": 1,
            "meaning": "A clipped valid block may have h>B; the proved h<=2*B bound permits equality.",
        },
        "formal_status": "Endpoint interpolation and phase rigidity are proved in ImplicitAffineFamily.lean and ImplicitFamilyRigidity.lean. These finite checks are independent arithmetic checks, not universal proofs.",
        "scope_limit": "Accepted supplied certificates do not establish a complete cover, efficient certificate construction, or a factoring result for the generated prime products.",
    }


def main() -> None:
    if len(sys.argv) != 1:
        raise SystemExit("This fixed finite checker accepts no arguments or target input.")
    checks = Checks()
    floor_result = check_floor_sum(checks)
    image_result = check_image_counts(checks)
    family_result = check_endpoint_families(checks)
    result = {
        "status": "passed",
        "scope": "Predetermined finite exact mathematical checks; no arbitrary input, large inputs, timing, or factoring claim.",
        "checker_source": Path(__file__).name,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "explicit_checks_total": sum(checks.counts.values()),
        "explicit_checks_by_label": dict(sorted(checks.counts.items())),
        "linear_floor_sum": floor_result,
        "image_counts": image_result,
        "endpoint_families": family_result,
    }
    rendered = json.dumps(result, indent=2) + "\n"
    receipts = HERE / "receipts"
    receipts.mkdir(exist_ok=True)
    (receipts / "implicit-checks.json").write_text(rendered, encoding="utf-8")
    (receipts / "implicit-output.txt").write_text(rendered, encoding="utf-8")
    print(rendered, end="")


if __name__ == "__main__":
    main()
