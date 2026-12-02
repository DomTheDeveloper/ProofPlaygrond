#!/usr/bin/env python3
"""Fixed finite checks of decision precision and divisor-boundary identities.

All targets are below 1024. Supplied primes are used only for identity checks;
there is no recovery driver, timing benchmark, or large-input interface.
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

    def quotient(n, d):
        return n // d if d else 0  # Lean natural division by zero.

    def divides(d, n):
        return n == 0 if d == 0 else n % d == 0

    for n in range(1, 129):
        for d in range(65):
            check("pointwise_boundary", quotient(n, d)-quotient(n-1, d) == int(divides(d, n)))
        for t in range(41):
            indices = range(2, t+1)
            upper = sum(quotient(n, d) for d in indices)
            lower = sum(quotient(n-1, d) for d in indices)
            true_count = sum(divides(d, n) for d in indices)
            check("prefix_boundary", upper-lower == true_count)
            # Each approximation has a large common bias; only its difference
            # has the certified small error. This is a premise check, not a way
            # to construct that bias or an approximation cheaply.
            bias = Fraction(10**6)
            estimate = (upper+bias+Fraction(1, 5))-(lower+bias-Fraction(1, 5))
            check("paired_error_cancellation", estimate-true_count == Fraction(2, 5))
            check("paired_error_decision", (estimate > Fraction(1, 2)) == (true_count > 0))

    primes = [p for p in range(2, 32) if all(p % d for d in range(2, isqrt(p)+1))]
    semiprime_cases = 0
    for i, p in enumerate(primes):
        for q in primes[i+1:]:
            n = p*q
            semiprime_cases += 1
            for t in range(isqrt(n)+1):
                actual = sum(n//d-(n-1)//d for d in range(2, t+1))
                check("semiprime_prefix_threshold", actual == int(p <= t))

    for length in range(9):
        for accepted in range(length+1):
            for zeros in range(accepted+1):
                character_sum = 2*accepted-length-zeros
                for numerator in range(-9, 10):
                    estimate = Fraction(character_sum) + Fraction(numerator, 10)
                    signal = length + estimate + zeros
                    check("character_precision_empty", (signal < 1) == (accepted == 0))
                    check("character_precision_nonempty", (signal > 1) == (accepted > 0))

    check("count_half_error_ambiguity", abs(Fraction(1, 2)-0) == abs(Fraction(1, 2)-1) == Fraction(1, 2))
    check("character_unit_error_ambiguity", abs(Fraction(1)-0) == abs(Fraction(1)-2) == 1)
    endpoint_controls = [((1, 1), (3, 5)), ((0, 1), (1, 3))]
    for actual, estimates in endpoint_controls:
        check("endpoint_certificate_precision", all(abs(4*x-a) <= 1 for x, a in zip(actual, estimates)))
    check("difference_only_information_loss", endpoint_controls[0][1][1]-endpoint_controls[0][1][0] ==
          endpoint_controls[1][1][1]-endpoint_controls[1][1][0] == 2 and
          endpoint_controls[0][0][1]-endpoint_controls[0][0][0] == 0 and
          endpoint_controls[1][0][1]-endpoint_controls[1][0][0] == 1)
    check("positive_target_hypothesis", sum(quotient(0,d)-quotient(0,d) for d in (2,3)) == 0
          and sum(divides(d,0) for d in (2,3)) == 2)
    check("necessary_filter_is_not_separation", [True, True][0] and not [False, True][0])

    source = Path(__file__)
    report = {
        "status": "passed", "checker_source": source.name,
        "checker_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "scope": "Fixed bounded mathematical checks; no recovery or performance experiment",
        "maximum_generated_product": primes[-2]*primes[-1],
        "supplied_distinct_prime_pairs": semiprime_cases,
        "counts": counts, "checks": sum(counts.values()),
        "precision_arithmetic": "Exact rational Fraction; no floating-point estimates",
        "counterexamples": {
            "count_error_equal_half": {"estimate": "1/2", "possible_counts": [0,1]},
            "doubled_count_error_equal_one": {"estimate": 1, "possible_doubled_counts": [0,2]},
            "endpoint_information": [
                {"counts": [1,1], "scale_four_estimates": [3,5], "radius": 1, "difference": 0},
                {"counts": [0,1], "scale_four_estimates": [1,3], "radius": 1, "difference": 1}],
            "necessary_filter": {"witnesses": [False,True], "survivors": [True,True]}}
    }
    (HERE / "receipts" / "decision-checks.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
