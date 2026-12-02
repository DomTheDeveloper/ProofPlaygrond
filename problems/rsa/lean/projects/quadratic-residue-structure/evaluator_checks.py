#!/usr/bin/env python3
"""Fixed finite checks of divisor-boundary shortcuts and block certificates.

This is a mathematical consistency audit, not a factoring or timing program.
It accepts no target input. Every product is generated from supplied small
primes below 64; all arithmetic, including error comparisons, is exact.
"""

from fractions import Fraction
import hashlib
import json
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def main():
    counts = {}

    def check(kind, condition):
        counts[kind] = counts.get(kind, 0) + 1
        if not condition:
            raise ValueError(f"Failed {kind} at case {counts[kind]}")

    def quantities(n, indices):
        floor_sum = sum(n // d for d in indices)
        harmonic = sum((Fraction(1, d) for d in indices), Fraction())
        remainder = sum((Fraction(n % d, d) for d in indices), Fraction())
        divisor_count = sum(n % d == 0 for d in indices)
        return floor_sum, harmonic, remainder, divisor_count

    # Prefixes include the empty cases. Adjacent comparisons at the full
    # cutoff inspect every potential constant-quotient plateau.
    literal_terms = 0
    distinct_current = 0
    distinct_previous = 0
    for n in range(1, 1025):
        cutoff = isqrt(n)
        for d in range(2, cutoff):
            check("current_adjacent_strict", n // (d + 1) < n // d)
            check("previous_adjacent_strict", (n - 1) // (d + 1) < (n - 1) // d)
        for t in range(cutoff + 1):
            indices = range(2, t + 1)
            f, h, r, c = quantities(n, indices)
            previous, _, r_previous, _ = quantities(n - 1, indices)
            check("current_quotient_image_card", len({n // d for d in indices}) == len(indices))
            check("previous_quotient_image_card", len({(n - 1) // d for d in indices}) == len(indices))
            check("current_harmonic_decomposition", f == n * h - r)
            check("previous_harmonic_decomposition", previous == (n - 1) * h - r_previous)
            check("remainder_boundary", r - r_previous == h - c)
            check("actual_divisor_boundary", f - previous == c)
            for bias in (Fraction(), Fraction(-len(indices), 2), Fraction(10**6)):
                estimate = (n * h + bias) - ((n - 1) * h + bias)
                check("common_bias_cancels", estimate == h)
                check("surrogate_paired_error", estimate - c == r - r_previous)
        full_indices = range(2, cutoff + 1)
        literal_terms += len(full_indices)
        distinct_current += len({n // d for d in full_indices})
        distinct_previous += len({(n - 1) // d for d in full_indices})

    # The decomposition does not require a prefix or a square-root cutoff.
    possible_indices = (1, 2, 3, 5, 7)
    for n in range(1, 129):
        for mask in range(1 << len(possible_indices)):
            indices = tuple(d for bit, d in enumerate(possible_indices) if mask & (1 << bit))
            f, h, r, c = quantities(n, indices)
            previous, _, r_previous, _ = quantities(n - 1, indices)
            check("finite_set_decomposition", f == n * h - r)
            check("finite_set_paired_identity", r - r_previous == h - c and f - previous == c)

    primes = [p for p in range(2, 64) if all(p % d for d in range(2, isqrt(p) + 1))]
    prime_pairs = 0
    eligible_queries = 0
    class_counts = {"zero_divisors": 0, "one_divisor": 0}
    for i, p in enumerate(primes):
        for q in primes[i + 1:]:
            n = p * q
            prime_pairs += 1
            for t in range(7, isqrt(n) + 1):
                f, h, r, c = quantities(n, range(2, t + 1))
                previous, _, r_previous, _ = quantities(n - 1, range(2, t + 1))
                eligible_queries += 1
                class_counts["one_divisor" if c else "zero_divisors"] += 1
                check("semiprime_true_count", c == int(p <= t) and c in (0, 1))
                check("harmonic_cutoff_bound", h >= Fraction(223, 140) > Fraction(3, 2))
                check("semiprime_surrogate_fails_precision", abs(h - c) > Fraction(1, 2))
                check("semiprime_residual_retains_count", r - r_previous == h - (f - previous))

    check("seven_cutoff_value", quantities(55, range(2, 8))[1] == Fraction(223, 140))
    # Six cannot replace seven in the universal failure statement.
    _, h_six, _, c_six = quantities(55, range(2, 7))
    check("six_cutoff_counterexample", 6 * 6 <= 55 and c_six == 1
          and abs(h_six - c_six) == Fraction(9, 20) < Fraction(1, 2))
    check("outside_cutoff_plateau", 10 // 4 == 10 // 5 == 2 and 5 * 5 > 10)

    # This fixed small grid checks finite curvature/endpoint certificates
    # against direct division at every represented denominator. It does not
    # construct a cover or locate the denominators outside a cover.
    certificate_candidates = 0
    certificates_accepted = 0
    certified_positions = 0
    blocks_below_square_root = 0
    for n in range(2, 257):
        for a in range(2, 17):
            intercept = n // a
            for step in (1, 2):
                for slope in (1, 2):
                    curvature = slope * step
                    linear = intercept * step - slope * a
                    for length in (1, 2, 3):
                        certificate_candidates += 1
                        accepted = (
                            linear * linear <= 4 * curvature * (n - 1 - intercept * a)
                            and n < (intercept + 1) * a
                            and n < (intercept - slope * length + 1) * (a + step * length)
                        )
                        if not accepted:
                            continue
                        certificates_accepted += 1
                        blocks_below_square_root += (a + step * length) ** 2 <= n
                        for j in range(length + 1):
                            d = a + step * j
                            value = intercept - slope * j
                            certified_positions += 1
                            check("certificate_current_quotient", n // d == value)
                            check("certificate_previous_quotient", (n - 1) // d == value)
                            check("certificate_no_divisor", n % d != 0)
                            check("certificate_prefix_width_bound",
                                  curvature * j * j <= 2 * (a + d) - 8)
                            if d * d <= n:
                                check("certificate_prefix_cutoff_bound", j * j < 4 * isqrt(n))

    # Supplied three-element example with distinct quotients. Its known prime
    # factors are not used by the certificate inequalities.
    block_example = {"n": 247, "a": 10, "h": 1, "L": 2, "A": 24, "B": 2}
    check("block_example_certificate", 4 * 2 * (247 - 1 - 24 * 10) >= (24 - 2 * 10) ** 2
          and 247 < 25 * 10 and 247 < (24 - 2 * 2 + 1) * (10 + 2))
    block_example["denominators"] = [10, 11, 12]
    block_example["current_quotients"] = [247 // d for d in (10, 11, 12)]
    block_example["previous_quotients"] = [246 // d for d in (10, 11, 12)]
    check("block_example_values", block_example["current_quotients"] ==
          block_example["previous_quotients"] == [24, 22, 20])

    # Endpoint quotient cells alone can miss an interior divisor. The finite
    # curvature condition rejects this explicit counterexample.
    check("endpoint_only_counterexample", all(
        (15 - 2 * j) * (6 + j) < 91 < (15 - 2 * j + 1) * (6 + j)
        for j in (0, 2)) and 91 % 7 == 0
        and not ((15 - 2 * 6) ** 2 <= 4 * 2 * (91 - 1 - 15 * 6)))
    check("strict_upper_endpoint_required", 250 == (24 + 1) * 10 and 250 % 10 == 0
          and (24 - 2 * 10) ** 2 <= 4 * 2 * (250 - 1 - 24 * 10))
    # The global-vertex bound is sufficient, not necessary. A rejected
    # certificate supplies no divisor information.
    check("certificate_is_not_complete", all(
        221 // (9 + j) == 220 // (9 + j) == 24 - 2 * j for j in range(3))
        and not ((24 - 2 * 9) ** 2 <= 4 * 2 * (221 - 1 - 24 * 9)))

    # Small instances of a symbolic family; the universal claim is proved
    # separately in Lean. These targets are not promised to be semiprimes.
    family_examples = []
    for length in range(1, 8):
        a = length * length + 2
        intercept = a + 2 * length
        n = (a + length) ** 2 + 1
        check("family_certificate", (intercept - a) ** 2 == 4 * (n - 1 - intercept * a)
              and n < (intercept + 1) * a
              and n < (intercept - length + 1) * (a + length))
        quotients = []
        for j in range(length + 1):
            d = a + j
            value = intercept - j
            check("family_below_square_cutoff", d * d < n)
            check("family_paired_quotient", n // d == (n - 1) // d == value)
            check("family_exclusion", n % d != 0)
            quotients.append(value)
        check("family_distinct_quotients", len(set(quotients)) == length + 1)
        family_examples.append({"L": length, "n": n, "first": a,
                                "last": a + length, "represented_positions": length + 1})

    examples = []
    for n, t in ((55, 6), (55, 7), (221, 7), (221, 12), (221, 13), (221, 14)):
        indices = range(2, t + 1)
        f, h, r, c = quantities(n, indices)
        previous, _, r_previous, _ = quantities(n - 1, indices)
        examples.append({
            "n": n, "cutoff": t, "floor_sum": f, "previous_floor_sum": previous,
            "actual_divisor_count": c, "harmonic_paired_estimate": str(h),
            "absolute_paired_error": str(abs(h - c)),
            "passes_strict_half_error": abs(h - c) < Fraction(1, 2),
            "remainder_difference": str(r - r_previous),
            "literal_terms": len(indices),
            "current_distinct_quotients": len({n // d for d in indices}),
            "previous_distinct_quotients": len({(n - 1) // d for d in indices}),
        })

    source = Path(__file__)
    report = {
        "status": "passed", "checker_source": source.name,
        "checker_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "scope": "Fixed exact arithmetic checks of specified shortcuts; no factor recovery, timing, or general lower bound",
        "maximum_general_prefix_target": 1024,
        "maximum_generated_product": primes[-2] * primes[-1],
        "supplied_distinct_prime_pairs": prime_pairs,
        "semiprime_prefix_queries_at_least_seven": eligible_queries,
        "semiprime_query_classes": class_counts,
        "counts": counts, "checks": sum(counts.values()),
        "arithmetic": "Exact integers and Fraction; no floating-point error estimates",
        "literal_grouping_totals": {
            "target_range": [1, 1024], "one_full_prefix_per_target": True,
            "terms_per_neighbor": literal_terms,
            "current_distinct_quotient_values": distinct_current,
            "previous_distinct_quotient_values": distinct_previous,
            "interpretation": "Literal equal-quotient group counts, not execution time or an arithmetic lower bound",
        },
        "examples": examples,
        "affine_block_checks": {
            "target_range": [2, 256], "starts": [2, 16], "steps": [1, 2],
            "quotient_slopes": [1, 2], "last_indices": [1, 2, 3],
            "intercept_rule": "floor(N/a)",
            "candidate_certificates": certificate_candidates,
            "accepted_certificates": certificates_accepted,
            "accepted_blocks_entirely_below_square_root": blocks_below_square_root,
            "represented_positions_with_multiplicity": certified_positions,
            "example": block_example,
            "interpretation": "Direct checks on a fixed grid; no complete cover, construction bound, or recovery benchmark",
        },
        "symbolic_family_checks": {
            "last_indices": [1, 7], "maximum_target": family_examples[-1]["n"],
            "semiprime_promise": False, "examples": family_examples,
        },
        "limits": [
            "The harmonic surrogate is N*H plus an N-independent common bias; richer estimates are not excluded.",
            "The quotient statement concerns positive indices at or below the square-root cutoff.",
            "Residuals and floor sums are evaluated directly here to check identities, not cheaply estimated.",
            "Block certification is sufficient only; a rejected certificate supplies no divisor information.",
            "No cryptographic-size input, factoring workflow, or performance extrapolation is included.",
        ],
    }
    destination = HERE / "receipts" / "evaluator-checks.json"
    destination.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
