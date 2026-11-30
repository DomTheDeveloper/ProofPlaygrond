"""Verify the estimates and finite examples in Locating the Sawtooth Survivor."""

import json
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
from math import isqrt, prod
from pathlib import Path

from evaluator_checks import jacobi
from prefix_rank import balanced_window
from verify_cutoff import primes_through


RSA = Path(__file__).resolve().parents[2]
DATA = RSA / "artifacts"
TOY_FACTORS = ((47, 83), (1009, 1999))


def rate_projection():
    """Use the challenge modulus only for its public window dimensions."""
    n = int((RSA / "code/signed-midpoints/rsa280/modulus.txt").read_text())
    assert len(str(n)) == 280 and n.bit_length() == 928 and n % 991889 == 422082
    low, high = balanced_window(n)
    width = high - low + 1
    smaller = width // 2
    depth = (width - 1).bit_length()
    assert depth == 460 and smaller.bit_length() == 459

    benchmark = DATA / "sawtooth-implicit-ranks/window-reach.jsonl"
    rows = [json.loads(s, parse_float=Decimal) for s in benchmark.read_text().splitlines()]
    row, = [r for r in rows if r["bits"] == 108]
    assert (row["left"], row["right"], row["workers"], row["cutoff"]) == (1, 0, 8, 251)

    primes = primes_through(251)[1:]
    period = prod(primes)
    min_survivors_per_period = prod((p - 1) // 2 for p in primes)
    survivors_lower = (smaller // period) * min_survivors_per_period
    assert survivors_lower > 28 * 10**120
    with localcontext() as ctx:
        ctx.prec = 18
        speed = Decimal(row["width"]) / row["total_seconds"]
        years = Decimal(width) * row["total_seconds"] / (Decimal(row["width"]) * 31_557_600)
    return {
        "decimal_digits": 280,
        "product_bits": 928,
        "checksum_mod_991889": 422082,
        "assumption": "distinct odd primes q < p <= 2*q",
        "low": low,
        "high": high,
        "width": width,
        "smaller_half": smaller,
        "worst_case_comparisons": depth,
        "cutoff_251_survivors_per_half_lower": survivors_lower,
        "baseline_bits": row["bits"],
        "baseline_workers": row["workers"],
        "baseline_cutoff": row["cutoff"],
        "baseline_positions": row["width"],
        "baseline_seconds": str(row["total_seconds"]),
        "baseline_positions_per_second": str(speed),
        "full_sweep_equivalent_julian_years": str(years),
        "arbitrary_table_marginal_order": smaller.bit_length(),
    }


def weight_certificates():
    reject = Fraction(2027, 5000)
    rows = []
    for base, cardinality_bits, failure_bits in ((4, 496, 286), (256, 997, 120)):
        mean = 1 - reject * (1 - Fraction(1, base))
        power = 2 + cardinality_bits + failure_bits
        assert (1 << power) * mean.numerator**1500 < mean.denominator**1500
        rows.append({
            "base": base,
            "draws": 1500,
            "cardinality_exponent": cardinality_bits,
            "failure_bits": failure_bits,
            "false_mass_threshold": "1/4",
            "per_draw_mean_numerator": mean.numerator,
            "per_draw_mean_denominator": mean.denominator,
        })
    return rows


def weighted_control(q, p, tests):
    for prime in (q, p):
        assert prime > 2 and prime % 2 and all(prime % d for d in range(3, isqrt(prime) + 1, 2))
    n = q * p
    true = (p + q) // 2
    low, high = balanced_window(n)
    size = len(tests)
    assert q < p <= 2 * q and low <= true <= high and size == 1500

    denominator = 4**size
    total = false_weight = sum_squares = correct = variance_checks = 0
    false_rejection_counts = []
    for u in range(low, high + 1):
        difference = u * u - n
        rejects = sum(jacobi(difference, a) == -1 for a in tests)
        weight = 4 ** (size - rejects)
        total += weight
        sum_squares += weight * weight
        if u == true:
            assert difference == ((p - q) // 2) ** 2 and rejects == 0
        else:
            assert isqrt(difference) ** 2 != difference
            false_rejection_counts.append(rejects)
            false_weight += weight
        contains_true = u >= true
        assert total - int(contains_true) * denominator == false_weight
        correct += (8 * total >= 5 * denominator) == contains_true
        h = u - low + 1
        if contains_true and h >= 2:
            variance_numerator = h * sum_squares - total * total
            assert 16 * variance_numerator > (16 * h - 25) * denominator**2
            variance_checks += 1
    assert correct == high - low + 1 and 4 * false_weight < denominator
    false_mass = Fraction(false_weight, denominator)
    # The largest e for which the full interval has false weight at most 2^-e.
    exponent = denominator.bit_length() - false_weight.bit_length()
    if false_weight * (1 << exponent) > denominator:
        exponent -= 1
    assert false_weight * (1 << exponent) <= denominator < false_weight * (1 << (exponent + 1))
    return {
        "n": n, "q": q, "p": p, "half_sum": true,
        "low": low, "high": high, "prefixes_checked": correct,
        "minimum_rejections_on_false": min(false_rejection_counts),
        "total_false_mass_numerator": false_mass.numerator,
        "total_false_mass_denominator": false_mass.denominator,
        "verified_inverse_power_of_two": exponent,
        "variance_prefixes_checked": variance_checks,
    }


def point_game_checks():
    cases = policies = 0
    for a in range(1, 9):
        for b in range(1, 9):
            for k in range(min(a, b) + 1):
                cases += 1
                if k == min(a, b):
                    assert max(Fraction(k, a), Fraction(k, b)) == 1
                    continue
                miss_left = Fraction(a - k, a)
                miss_right = Fraction(b - k, b)
                weight = miss_right / (miss_left + miss_right)
                error = weight * miss_left
                assert error == (1 - weight) * miss_right
                # Test the matching prior against both defaults for all allocations.
                for left in range(k + 1):
                    for right in range(k - left + 1):
                        assert weight * Fraction(a - left, a) >= error
                        assert (1 - weight) * Fraction(b - right, b) >= error
                        policies += 2
    return {"size_budget_cases": cases, "symmetric_policy_allocations_checked": policies}


def joint_table_checks():
    cases = tables = ambiguous = 0
    for tests in range(1, 4):
        all_pass = (1 << tests) - 1
        outcomes = range(all_pass + 1)
        for h in range(1, 7):
            masks = [[x for x in outcomes if x.bit_count() <= j] for j in range(tests + 1)]
            summaries = [{} for _ in masks]
            for rows in combinations_with_replacement(outcomes, h):
                survivors = rows.count(all_pass)
                if survivors > 1:
                    continue
                tables += 1
                counts = [sum((row & mask) == mask for row in rows) for mask in outcomes]
                for indices, bucket in zip(masks, summaries):
                    key = tuple(counts[m] for m in indices)
                    bucket.setdefault(key, set()).add(survivors)
            for order, bucket in enumerate(summaries):
                collision = any(values == {0, 1} for values in bucket.values())
                assert collision == (order < tests and 2**order <= h)
                cases += 1
                ambiguous += int(collision)
    return {"sizes_and_orders": cases, "half_tables": tables, "admitting_opposite_sides": ambiguous}


def main():
    raw = (DATA / "sawtooth-isolation-tests/jacobi-1500.hex").read_bytes()
    digest = sha256(raw).hexdigest()
    assert digest == "a2b715bb88c687ef8043fb89c38abb2c0aceaaf5c006923adf0aa7f3d2232bc5"
    tests = [int(line, 16) for line in raw.splitlines()]
    return {
        "public_dimensions": rate_projection(),
        "weight_certificates": weight_certificates(),
        "denominator_list_sha256": digest,
        "toy_prefixes": [weighted_control(q, p, tests) for q, p in TOY_FACTORS],
        "point_game": point_game_checks(),
        "joint_counts": joint_table_checks(),
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
