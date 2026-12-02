#!/usr/bin/env python3
"""Fixed finite arithmetic checks for varying families and bilinear products.

The only optional argument is --output PATH for a JSON receipt. All arithmetic
domains are fixed below. This is not a factoring driver or an asymptotic
benchmark. Polynomial multiplication and evaluation deliberately use naive
small-input arithmetic; the universal Lean proofs are separate evidence.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent
LEAN_SOURCES = (
    "AffineBlockCertificate.lean", "VaryingAffineFamily.lean",
    "BilinearRectangle.lean", "BilinearBudget.lean",
)
FAMILY_835 = (835, 19, 2, 43, 4, 1, 1, 2, 1, 1, 3)
RING_MODULI = (None, 1, 2, 3, 4, 6, 8, 9, 12)
ROW_VALUES = ((), (0,), (0, 1), (0, 0, 1), (-1, 0, 2), (0, 4))
BILINEAR_PARAMETERS = (
    (0, 0, 0, 0), (3, 2, 1, 0), (2, -1, 2, 3),
    (1, 1, 1, 2), (-2, 0, -1, 1),
)


class Checks:
    """Count explicit tests; running Python with -O does not remove them."""

    def __init__(self) -> None:
        self.counts: Counter[str] = Counter()

    def require(self, condition: bool, label: str) -> None:
        self.counts[label] += 1
        if not condition:
            raise AssertionError(f"Failed explicit check: {label}")


def quartic_value(coefficients: tuple[int, ...], r: int) -> int:
    return sum(coefficient * r ** degree for degree, coefficient in enumerate(coefficients))


def bernstein_controls(coefficients: tuple[int, ...], length: int) -> tuple[int, ...]:
    c0, c1, c2, c3, c4 = coefficients
    return (
        12 * c0,
        12 * c0 + 3 * c1 * length,
        12 * c0 + 6 * c1 * length + 2 * c2 * length ** 2,
        12 * c0 + 9 * c1 * length + 6 * c2 * length ** 2 + 3 * c3 * length ** 3,
        12 * (c0 + c1 * length + c2 * length ** 2 + c3 * length ** 3 + c4 * length ** 4),
    )


def margin_coefficients(N: int, a: int, h: int, A: int, B: int,
                        u: int, v: int, w: int, z: int) -> tuple[int, ...]:
    s0 = A * h + B * a
    s1 = A * w - h * v + B * u + a * z
    s2 = z * u - w * v
    return (
        4 * (N - 1) * B * h - s0 ** 2,
        4 * (N - 1) * (B * w + h * z) - 2 * s0 * s1,
        4 * (N - 1) * w * z - s1 ** 2 - 2 * s0 * s2,
        -2 * s1 * s2, -s2 ** 2,
    )


def block_conditions(N: int, a: int, h: int, A: int, B: int, L: int) -> dict[str, bool]:
    return {
        "positive_target": N > 0, "positive_origin": a > 0,
        "positive_step": h > 0, "positive_drop": B > 0, "positive_length": L > 0,
        "maximum_bound": (A * h - B * a) ** 2 <= 4 * B * h * (N - 1 - A * a),
        "left_upper": N < (A + 1) * a,
        "right_upper": N < (A - B * L + 1) * (a + h * L),
    }


def check_quartics(checks: Checks) -> dict:
    expansion_cases = certified_values = certified_intervals = 0
    for coefficients in product(range(-2, 3), repeat=5):
        for length in range(4):
            controls = bernstein_controls(coefficients, length)
            accepted = length > 0 and min(controls) >= 0
            certified_intervals += accepted
            for r in range(-1, length + 2):
                expected = 12 * length ** 4 * quartic_value(coefficients, r)
                expanded = sum(weight * control * r ** k * (length - r) ** (4 - k)
                               for k, (weight, control) in
                               enumerate(zip((1, 4, 6, 4, 1), controls)))
                checks.require(expected == expanded, "quartic_bernstein_expansion")
                expansion_cases += 1
                if accepted and 0 <= r <= length:
                    checks.require(quartic_value(coefficients, r) >= 0,
                                   "quartic_nonnegative_from_accepted_controls")
                    certified_values += 1
    margin_cases = 0
    parameter_domains = ((2, 17, 129, 835), (1, 3), (1, 2), (-1, 4),
                         (1, 3), (0, 1), (0, 2), (0, 1), (-1, 0, 1))
    for parameters in product(*parameter_domains):
        N, a, h, A, B, u, v, w, z = parameters
        coefficients = margin_coefficients(*parameters)
        for r in range(-2, 5):
            weighted = (A - v * r) * (h + w * r) + (B + z * r) * (a + u * r)
            direct = 4 * (B + z * r) * (h + w * r) * (N - 1) - weighted ** 2
            checks.require(quartic_value(coefficients, r) == direct,
                           "varying_margin_expansion")
            margin_cases += 1
    endpoint_control = (0, -2, 1, 0, 0)
    conservative_control = (1, -2, 1, 0, 0)
    checks.require(quartic_value(endpoint_control, 0) == 0
                   and quartic_value(endpoint_control, 2) == 0
                   and quartic_value(endpoint_control, 1) == -1,
                   "nonnegative_endpoints_do_not_control_quartic_interior")
    checks.require(min(bernstein_controls(endpoint_control, 2)) < 0,
                   "bernstein_rejects_negative_interior_control")
    checks.require(all(quartic_value(conservative_control, r) >= 0 for r in range(3))
                   and min(bernstein_controls(conservative_control, 2)) < 0,
                   "bernstein_certificate_is_only_sufficient")
    return {
        "coefficient_domain": [-2, -1, 0, 1, 2], "coefficient_tuples": 5 ** 5,
        "interval_lengths": [0, 1, 2, 3], "index_domain": "-1 <= r <= length+1",
        "bernstein_expansion_cases": expansion_cases,
        "accepted_positive_length_control_sets": certified_intervals,
        "certified_integer_values_checked": certified_values,
        "margin_parameter_order": ["N", "a", "h", "A", "B", "u", "v", "w", "z"],
        "margin_parameter_domains": parameter_domains,
        "margin_index_range": [-2, 4], "margin_expansion_cases": margin_cases,
        "negative_controls": {
            "endpoint_only": {"coefficients": endpoint_control, "length": 2,
                              "controls": bernstein_controls(endpoint_control, 2)},
            "sufficient_not_necessary": {
                "coefficients": conservative_control, "length": 2,
                "controls": bernstein_controls(conservative_control, 2)},
        },
    }


def check_family_835(checks: Checks) -> dict:
    N, a, h, A, B, L, u, v, w, z, length = FAMILY_835
    signs = {"u_nonnegative": u >= 0, "v_nonnegative": v >= 0,
             "w_nonnegative": w >= 0, "row_length_positive": length > 0,
             "right_quotient_drift_nonnegative": v + z * L >= 0}
    for name, condition in signs.items():
        checks.require(condition, "family_835_sign_" + name)
    coefficients = margin_coefficients(N, a, h, A, B, u, v, w, z)
    controls = bernstein_controls(coefficients, length)
    checks.require(coefficients == (444, -72, -184, 124, -1),
                   "family_835_exact_margin_coefficients")
    checks.require(controls == (5328, 4680, 720, 3492, 22068),
                   "family_835_exact_bernstein_controls")
    for control in controls:
        checks.require(control >= 0, "family_835_nonnegative_bernstein_control")
    rows, indexed, indexed_products = [], [], []
    for r in range(length + 1):
        origin, step, intercept, drop = a + u * r, h + w * r, A - v * r, B + z * r
        conditions = block_conditions(N, origin, step, intercept, drop, L)
        for name, condition in conditions.items():
            checks.require(condition, "family_835_row_certificate_" + name)
        checks.require(quartic_value(coefficients, r) >= 0, "family_835_row_margin")
        values, quotients = [], []
        for j in range(L + 1):
            d, quotient = origin + step * j, intercept - drop * j
            checks.require(N // d == quotient, "family_835_current_quotient")
            checks.require((N - 1) // d == quotient, "family_835_previous_quotient")
            checks.require(N % d != 0, "family_835_nondivisibility")
            checks.require(d * d <= N, "family_835_below_square_root")
            shifted_product = (w * r + h) * (w * j + u)
            checks.require(w * d == shifted_product + w * a - h * u,
                           "family_835_shifted_product_identity")
            indexed.append(d)
            indexed_products.append(shifted_product)
            values.append(d)
            quotients.append(quotient)
        rows.append({"row": r, "origin": origin, "step": step,
                     "intercept": intercept, "drop": drop,
                     "denominators": values, "paired_quotients": quotients})
    checks.require(indexed == [19, 21, 20, 23, 21, 25, 22, 27], "family_835_exact_indexed_values")
    checks.require(len(indexed) == 8 and len(set(indexed)) == 7,
                   "family_835_eight_indexed_seven_distinct")
    checks.require(Counter(indexed)[21] == 2, "family_835_repeated_twenty_one")
    checks.require(len(set(indexed_products)) == 7, "family_835_product_image_cardinality")
    for i in range(len(indexed)):
        for j in range(len(indexed)):
            checks.require((indexed[i] == indexed[j]) == (indexed_products[i] == indexed_products[j]),
                           "family_835_collision_equivalence")
    indexed_boundary = sum(N // d - (N - 1) // d for d in indexed)
    distinct_boundary = sum(N // d - (N - 1) // d for d in set(indexed))
    checks.require(indexed_boundary == distinct_boundary == 0, "family_835_paired_boundaries_zero")
    return {"parameter_order": ["N", "a", "h", "A", "B", "L", "u", "v", "w", "z", "R"],
            "parameters": FAMILY_835, "sign_conditions": signs, "coefficients": coefficients,
            "bernstein_controls": controls, "rows": rows, "indexed_count": len(indexed),
            "distinct_count": len(set(indexed)), "distinct_values": sorted(set(indexed)),
            "indexed_boundary": indexed_boundary, "distinct_boundary": distinct_boundary}


def reduce_ring(value: int, modulus: int | None) -> int:
    return value if modulus is None else value % modulus


def ring_product(values, modulus: int | None) -> int:
    result = reduce_ring(1, modulus)
    for value in values:
        result = reduce_ring(result * value, modulus)
    return result


def polynomial_multiply(left: tuple[int, ...], right: tuple[int, ...],
                        modulus: int | None) -> tuple[int, ...]:
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, first in enumerate(left):
        for j, second in enumerate(right):
            coefficients[i + j] = reduce_ring(coefficients[i + j] + first * second, modulus)
    while len(coefficients) > 1 and coefficients[-1] == 0:
        coefficients.pop()
    return tuple(coefficients)


def polynomial_evaluate(coefficients: tuple[int, ...], x: int, modulus: int | None) -> int:
    result = 0
    for coefficient in reversed(coefficients):
        result = reduce_ring(result * x + coefficient, modulus)
    return result


def bilinear_value(a: int, u: int, h: int, w: int, r: int, j: int) -> int:
    return a + u * r + h * j + w * r * j


def check_block_products(checks: Checks) -> dict:
    polynomial_count = evaluation_count = rectangle_count = 0
    coverage: Counter[str] = Counter()
    for parameters, rows, modulus, width in product(BILINEAR_PARAMETERS, ROW_VALUES, RING_MODULI, range(4)):
        a, u, h, w = parameters
        polynomial = (reduce_ring(1, modulus),)
        for r in rows:
            for j in range(width):
                factor = (bilinear_value(a, u, h, w, r, j), width * (h + w * r))
                polynomial = polynomial_multiply(polynomial, factor, modulus)
        checks.require(len(polynomial) - 1 <= len(rows) * width, "block_polynomial_degree_bound")
        polynomial_count += 1
        for block in range(6):
            direct = ring_product((bilinear_value(a, u, h, w, r, width * block + j)
                                   for r in rows for j in range(width)), modulus)
            checks.require(polynomial_evaluate(polynomial, block, modulus) == direct,
                           "unscaled_block_polynomial_evaluation")
            evaluation_count += 1
        for blocks, tail in product((0, 1, 2, 5), range(3)):
            values = [bilinear_value(a, u, h, w, r, j)
                      for r in rows for j in range(width * blocks + tail)]
            direct = ring_product(values, modulus)
            evaluations = ring_product((polynomial_evaluate(polynomial, k, modulus)
                                        for k in range(blocks)), modulus)
            tail_product = ring_product((bilinear_value(a, u, h, w, r, width * blocks + j)
                                        for r in rows for j in range(tail)), modulus)
            aggregate = reduce_ring(evaluations * tail_product, modulus)
            checks.require(direct == aggregate, "unscaled_rectangle_block_tail_identity")
            rectangle_count += 1
            coverage["empty_row_cases"] += not rows
            coverage["zero_width_cases"] += width == 0
            coverage["zero_block_count_cases"] += blocks == 0
            coverage["tail_at_least_width_cases"] += tail >= width
            reduced_rows = [reduce_ring(r, modulus) for r in rows]
            coverage["repeated_row_residue_cases"] += len(set(reduced_rows)) < len(rows)
            if modulus is not None:
                coverage["repeated_evaluation_residue_cases"] += blocks > modulus
                coverage["composite_modulus_cases"] += modulus in (4, 6, 8, 9, 12)
                coverage["nonunit_row_step_cases"] += any(gcd(h + w * r, modulus) != 1 for r in rows)
                checks.require((gcd(aggregate, modulus) == 1)
                               == all(gcd(d, modulus) == 1 for d in values),
                               "modular_aggregate_unit_equivalence")
                for prime in (2, 3):
                    if modulus % prime == 0:
                        checks.require((aggregate % prime == 0) == any(d % prime == 0 for d in values),
                                       "modular_aggregate_prime_support")
                        checks.require(any(d % prime == 0 for d in values)
                                       == any(d % prime == 0 for d in set(values)),
                                       "prime_support_ignores_duplicate_values")
    for name, count in coverage.items():
        checks.require(count > 0, "block_case_coverage_" + name)
    return {
        "coefficient_ring_moduli": RING_MODULI,
        "ring_note": "null denotes the integers; modulus 1 is the zero ring.",
        "row_value_lists": ROW_VALUES, "parameter_order": ["a", "u", "h", "w"],
        "parameter_cases": BILINEAR_PARAMETERS, "widths": [0, 1, 2, 3],
        "block_counts": [0, 1, 2, 5], "tail_lengths": [0, 1, 2],
        "evaluation_indices": [0, 1, 2, 3, 4, 5], "polynomials_constructed": polynomial_count,
        "individual_evaluations_checked": evaluation_count, "rectangle_identities_checked": rectangle_count,
        "case_coverage": dict(sorted(coverage.items())),
        "arithmetic": "Naive coefficient convolution, Horner evaluation, and direct indexed products.",
        "multiplicity_note": "Indices are retained before reduction; row values and evaluation residues may repeat.",
    }


def check_budgets(checks: Checks) -> dict:
    cases, examples = 0, []
    for A in range(1, 129):
        for B in range(A, 129):
            width = isqrt(B // A)
            blocks, remainder = divmod(B, width)
            degree, tail = A * width, A * remainder
            scalar_count = degree + blocks + tail
            checks.require(width > 0, "balanced_positive_width")
            checks.require(width ** 2 <= B // A < (width + 1) ** 2, "balanced_integer_sqrt_bracket")
            checks.require(B == width * blocks + remainder, "balanced_exact_division")
            checks.require(0 <= remainder < width, "balanced_tail_remainder_bound")
            checks.require(degree ** 2 <= A * B, "balanced_degree_square_bound")
            checks.require(blocks ** 2 < 4 * A * B, "balanced_evaluation_square_bound")
            checks.require(tail < degree, "balanced_tail_factor_bound")
            checks.require(scalar_count ** 2 < 16 * A * B, "balanced_total_scalar_square_bound")
            cases += 1
            if (A, B) in ((1, 1), (3, 40), (8, 128), (128, 128)):
                examples.append({"A": A, "B": B, "width": width, "blocks": blocks,
                                 "remainder": remainder, "degree_bound": degree,
                                 "tail_factors": tail, "scalar_count": scalar_count})
    checks.require(cases == 8256, "balanced_fixed_domain_cardinality")
    return {"domain": "1 <= A <= B <= 128", "cases": cases, "examples": examples,
            "scope": "Counts polynomial factors, evaluation locations, and tail factors; no arithmetic-operation or bit-cost claim."}


def check_nondivisor_counterexample(checks: Checks) -> dict:
    N, a, h, A, B, L = 129, 6, 1, 21, 3, 1
    conditions = block_conditions(N, a, h, A, B, L)
    for name, condition in conditions.items():
        checks.require(condition, "nondivisor_counterexample_certificate_" + name)
    values = [a + h * j for j in range(L + 1)]
    for j, d in enumerate(values):
        checks.require(N % d != 0, "nondivisor_counterexample_entry_does_not_divide")
        checks.require(d * d <= N, "nondivisor_counterexample_below_square_root")
        checks.require(N // d == (N - 1) // d == A - B * j,
                       "nondivisor_counterexample_paired_quotient")
    aggregate = prod(values)
    checks.require(values == [6, 7] and aggregate == 42, "nondivisor_counterexample_exact_product")
    checks.require(gcd(N, aggregate) == 3, "nondivisor_counterexample_product_gcd_three")
    checks.require(gcd(N, values[0]) == 3, "nondivisor_counterexample_entry_need_not_be_coprime")
    return {"parameters_N_a_h_A_B_L": [N, a, h, A, B, L], "certificate_conditions": conditions,
            "represented_values": values, "paired_quotients": [21, 18], "indexed_boundary": 0,
            "product": aggregate, "product_gcd_with_N": gcd(N, aggregate),
            "individual_gcds_with_N": [gcd(N, d) for d in values],
            "meaning": "No represented value divides N, yet their product has a nonunit residue modulo N. Divisor-exclusion certificates do not imply a unit product."}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--output", type=Path, help="Also write the source-bound JSON receipt to this path.")
    args = parser.parse_args()
    if args.output is not None and args.output.resolve() in {
            Path(__file__).resolve(), *(HERE / name for name in LEAN_SOURCES)}:
        parser.error("The receipt output must not overwrite the checker or its Lean source files.")
    checks = Checks()
    sections = {
        "quartic_bernstein": check_quartics(checks),
        "varying_family_835": check_family_835(checks),
        "bilinear_block_products": check_block_products(checks),
        "balanced_budgets": check_budgets(checks),
        "nondivisor_gcd_counterexample": check_nondivisor_counterexample(checks),
    }
    result = {
        "schema_version": 1, "status": "passed",
        "scope": "Fixed finite exact arithmetic checks; no arbitrary target input, timing, factoring driver, or asymptotic benchmark.",
        "checker_source": Path(__file__).name,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "lean_source_sha256": {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
                               for name in LEAN_SOURCES},
        "source_binding_note": "Hashes identify the checked source snapshot; these finite Python checks do not replace Lean compilation or a proof audit.",
        "explicit_checks_total": sum(checks.counts.values()),
        "explicit_checks_by_label": dict(sorted(checks.counts.items())),
        **sections,
    }
    rendered = json.dumps(result, indent=2) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")


if __name__ == "__main__":
    main()
