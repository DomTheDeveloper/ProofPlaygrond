"""Exact bounded audit of geometric_batch; no factor search and no timings."""
from dataclasses import fields
import hashlib
import json
from math import gcd
from pathlib import Path
import random

from batch_kernel import OperationCounts, PolynomialKernel
from geometric_batch import GeometricCounts, geometric_evaluate, geometric_values


HERE = Path(__file__).resolve().parent
PRODUCT_CATEGORIES = (
    "setup_modular_products",
    "coefficient_weight_products",
    "left_chirp_products",
    "convolution_chirp_products",
    "output_chirp_products",
    "output_weight_products",
)


def horner_values(modulus, coefficients, gamma, count):
    """Independent oracle: builtin modular power and direct Horner."""
    answer = []
    for j in range(count):
        x = pow(gamma, j, modulus)
        value = 0
        for coefficient in reversed(coefficients):
            value = (value*x + coefficient) % modulus
        answer.append(value)
    return answer


def add_counts(total, current):
    for field in fields(current):
        name = field.name
        value = getattr(current, name)
        if name.startswith("max_") or "_max_" in name:
            setattr(total, name, max(getattr(total, name), value))
        else:
            setattr(total, name, getattr(total, name) + value)


def one_case(label, modulus, coefficients, gamma, count):
    ring_counts, geo_counts = OperationCounts(), GeometricCounts()
    values = geometric_evaluate(
        PolynomialKernel(modulus, ring_counts),
        coefficients, gamma, count, stats=geo_counts,
    )
    expected = horner_values(modulus, coefficients, gamma, count)
    assert values == expected, (label, modulus, coefficients, gamma, count)
    poly = [coefficient % modulus for coefficient in coefficients]
    while poly and poly[-1] == 0:
        poly.pop()
    degree = max(0, len(poly)-1)
    active = len(poly) >= 2 and count > 0
    assert ring_counts.packed_integer_products == int(active)
    assert ring_counts.kronecker_multiplications == int(active)
    assert ring_counts.schoolbook_multiplications == 0
    assert ring_counts.polynomial_multiplications == int(active)
    assert ring_counts.truncated_multiplications == int(active)
    assert geo_counts.convolution_calls == int(active)
    assert geo_counts.inverse_calls == 1
    assert geo_counts.normalized_coefficients == len(coefficients)
    assert geo_counts.normalized_bases == 1
    assert geo_counts.input_modular_reductions == len(coefficients) + 1
    assert ring_counts.modular_products == sum(
        getattr(geo_counts, category) for category in PRODUCT_CATEGORIES
    )
    if active:
        scalar_without_setup = (
            ring_counts.modular_products - geo_counts.setup_modular_products
        )
        assert scalar_without_setup == 5*degree + 5*count - 3
        assert geo_counts.setup_power_calls == 2
        assert ring_counts.max_convolution_length == 2*degree + count
        assert geo_counts.max_full_convolution_length == 2*degree + count
        assert geo_counts.retained_convolution_coefficients == degree + count
        assert ring_counts.represented_coefficient_pairs == (degree+1)*(degree+count)
    else:
        assert geo_counts.setup_power_calls == 0
        assert ring_counts.modular_products == 0
    record = {
        "label": label,
        "N": modulus,
        "gamma_mod_N": gamma % modulus,
        "effective_degree": degree,
        "count": count,
        "nonconstant_convolution": active,
        "first_values": values[:4],
        "last_values": values[-4:] if values else [],
        "values_sha256": hashlib.sha256(
            json.dumps(values, separators=(",", ":")).encode()
        ).hexdigest(),
        "kernel_counts": ring_counts.to_dict(),
        "geometric_counts": geo_counts.to_dict(),
    }
    return record, ring_counts, geo_counts


def check_errors():
    cases = [
        ("nonunit_composite", lambda: geometric_values(12, [1, 2], 6, 3), ValueError),
        ("nonunit_empty", lambda: geometric_values(12, [], 6, 0), ValueError),
        ("nonunit_constant", lambda: geometric_values(12, [2], 6, 3), ValueError),
        ("boolean_base", lambda: geometric_values(12, [1], True, 2), TypeError),
        ("boolean_count", lambda: geometric_values(12, [1], 5, True), TypeError),
        ("boolean_coefficient", lambda: geometric_values(12, [True], 5, 2), TypeError),
        ("negative_count", lambda: geometric_values(12, [1], 5, -1), ValueError),
        ("count_limit", lambda: geometric_values(12, [1], 5, 2049), ValueError),
        ("sum_limit", lambda: geometric_values(12, [1, 1], 5, 2048), ValueError),
        ("raw_degree_limit", lambda: geometric_values(12, [0]*2050, 5, 0), ValueError),
        ("modulus_limit", lambda: geometric_values(2**40+1, [1], 1, 1), ValueError),
        ("small_modulus", lambda: geometric_values(1, [1], 1, 1), ValueError),
        (
            "kernel_internal_degree_limit",
            lambda: geometric_evaluate(PolynomialKernel(12, degree_cap=2), [1, 1], 5, 3),
            ValueError,
        ),
    ]
    passed = []
    for label, call, exception in cases:
        try:
            call()
        except exception:
            passed.append(label)
        else:
            raise AssertionError((label, "expected rejection"))
    return passed


def check_cumulative_counters():
    ring, geo = OperationCounts(), GeometricCounts()
    kernel = PolynomialKernel(21, ring)
    inputs = [
        ([1, 3, 7], 2, 8),
        ([20, 1], 1, 6),
        ([], 2, 3),
        ([3], 2, 0),
    ]
    for coefficients, gamma, count in inputs:
        assert geometric_evaluate(
            kernel, coefficients, gamma, count, stats=geo
        ) == horner_values(21, coefficients, gamma, count)
    assert geo.calls == 4 and geo.inverse_calls == 4
    assert ring.packed_integer_products == 2
    assert ring.modular_products == sum(getattr(geo, key) for key in PRODUCT_CATEGORIES)
    return {
        "calls": geo.calls,
        "convolutions": ring.packed_integer_products,
        "all_passed": True,
    }


def main():
    rng = random.Random(20261202)
    source_paths = [HERE / "batch_kernel.py", HERE / "geometric_batch.py"]
    source_hashes = {
        path.name: hashlib.sha256(path.read_bytes()).hexdigest()
        for path in source_paths
    }
    cases = [
        ("empty_polynomial_empty_points", 12, [], 5, 0),
        ("empty_polynomial", 12, [], 5, 17),
        ("zero_polynomial", 15, [0, 0, 0], 2, 12),
        ("zero_after_reduction", 15, [30, -45, 0], 2, 12),
        ("constant", 21, [37], 2, 11),
        ("constant_with_trailing_zeros", 21, [-1, 0, 42], 2, 11),
        ("nonconstant_empty_points", 21, [1, 2, 3], 2, 0),
        ("one_point", 35, [-5, 7, 11, 0, 3], 2, 1),
        ("gamma_one", 49, [1, 7, -11, 20], 1, 19),
        ("gamma_one_zero_values", 15, [-1, 1], 1, 20),
        ("period_two_mod_eight", 8, [1, 2, 3, 4, 5], 3, 23),
        ("minus_one_base", 27, [-1, 2, -3, 4], -1, 24),
        ("large_signed_base", 35, [9, -10, 17], -(3*35+1), 18),
        ("large_signed_coefficients", 77, [2**300+9, -2**250, 77*2**200, 1], 2, 15),
        ("tiny_ring", 2, [1, 1, 1, 1], 1, 8),
        ("nilpotent_coefficients", 16, [8, 4, 2, 8, 12], 3, 31),
    ]
    for index in range(300):
        modulus = rng.randrange(2, 32769)*rng.randrange(2, 32769)
        gamma = rng.randrange(1, modulus)
        while gcd(gamma, modulus) != 1:
            gamma = rng.randrange(1, modulus)
        degree = rng.randrange(0, 49)
        count = rng.randrange(0, 71)
        coefficients = [rng.randrange(-2*modulus, 2*modulus+1) for _ in range(degree+1)]
        coefficients += [0] * rng.randrange(0, 4)
        cases.append((f"generated_{index}", modulus, coefficients, gamma, count))
    # Boundary cases exercise the retained-degree cap and the larger internal
    # packed product, without changing the fixed algorithm or timing it.
    cases.extend([
        ("boundary_constant", 2**40, [2**39+7], 3, 2048),
        ("boundary_degree_one_gamma_one", 2**40, [2**40-1, 1], 1, 2047),
        ("boundary_max_internal_convolution", 2**40-1,
         [rng.randrange(2**40-1) for _ in range(2048)], 2, 1),
        ("boundary_balanced", 2**40,
         [rng.randrange(2**40) for _ in range(1025)], 5, 1024),
        ("boundary_zero_points", 2**40,
         [rng.randrange(2**40) for _ in range(2049)], 3, 0),
    ])
    total_ring, total_geo = OperationCounts(), GeometricCounts()
    records = []
    for case in cases:
        record, ring, geo = one_case(*case)
        add_counts(total_ring, ring)
        add_counts(total_geo, geo)
        # Preserve complete diagnostics for named edge/boundary cases.
        if not record["label"].startswith("generated_"):
            records.append(record)
    rejected = check_errors()
    cumulative = check_cumulative_counters()
    assert geometric_values(35, [3, 7, 11], 2, 5) == horner_values(35, [3, 7, 11], 2, 5)
    for path in source_paths:
        assert hashlib.sha256(path.read_bytes()).hexdigest() == source_hashes[path.name]
    report = {
        "all_checks_passed": True,
        "purpose": "Generic modular polynomial evaluation only; no timings or factor search.",
        "seed": 20261202,
        "horner_comparison_cases": len(cases),
        "generated_cases": 300,
        "invalid_inputs_rejected": rejected,
        "cumulative_counter_check": cumulative,
        "source_sha256": source_hashes,
        "aggregate_kernel_counts": total_ring.to_dict(),
        "aggregate_geometric_counts": total_geo.to_dict(),
        "named_cases": records,
        "scope": {
            "maximum_modulus": 2**40,
            "maximum_degree_plus_count": 2048,
            "repeated_geometric_points_allowed": True,
            "unit_base_required": True,
            "one_packed_product_per_nonconstant_nonempty_case": True,
            "setup_and_inverse_charged": True,
        },
    }
    target = HERE / "geometric_audit_results.json"
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({
        "all_checks_passed": True,
        "horner_comparison_cases": len(cases),
        "invalid_input_checks": len(rejected),
        "packed_products": total_ring.packed_integer_products,
        "maximum_full_convolution_length": total_ring.max_convolution_length,
        "maximum_packed_operand_bits": total_ring.max_packed_operand_bits,
        "source_sha256": source_hashes,
        "results": str(target),
    }, indent=2))


if __name__ == "__main__":
    main()
