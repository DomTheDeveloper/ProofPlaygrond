"""Bounded finite-field observations; no integer-factor recovery interface."""

from collections import Counter
from math import gcd, log2, prod
from pathlib import Path
import json


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
CRT_PRIME_LISTS = ((3, 5), (5, 7), (7, 11), (3, 5, 7), (3, 11))


def chi(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def entropy(counter):
    total = sum(counter.values())
    return -sum((count / total) * log2(count / total) for count in counter.values())


def field_counter(p, r):
    return Counter(pow((u + r * pow(u, -1, p)) % p, 2, p) for u in range(1, p))


def main():
    counts = Counter()
    max_error = 0.0
    information = []
    crt_results = []

    for p in PRIMES:
        conditional_entropy_sum = 0.0
        unconditional = Counter()
        for r in range(1, p):
            outputs = field_counter(p, r)
            a = 1 + (chi(r, p) + chi(-r, p)) // 2
            b_numerator = p - 1 - 2 * a
            assert b_numerator % 4 == 0
            b = b_numerator // 4
            predicted_count = (p + 1 + chi(r, p) + chi(-r, p)) // 4
            assert len(outputs) == predicted_count == a + b
            assert Counter(outputs.values()) == Counter({2: a, 4: b})
            assert all(len({u, (-u) % p, (r * pow(u, -1, p)) % p,
                            (-r * pow(u, -1, p)) % p})
                       == outputs[pow((u + r * pow(u, -1, p)) % p, 2, p)]
                       for u in range(1, p))
            counts["field_product_classes"] += 1
            counts["exact_fiber_checks"] += p - 1

            for y in range(p):
                membership = chi(y, p) >= 0 and chi(y - 4 * r, p) >= 0
                assert membership == (y in outputs)
                counts["membership_checks"] += 1

            predicted_entropy = log2(p - 1) - 2 + 2 * a / (p - 1)
            measured_entropy = entropy(outputs)
            error = abs(measured_entropy - predicted_entropy)
            max_error = max(max_error, error)
            assert error < 1e-12
            conditional_entropy_sum += measured_entropy
            unconditional.update(outputs)
            counts["conditional_entropy_checks"] += 1

            collapse = p == 3 or (p == 5 and chi(r, p) == -1)
            assert (len(outputs) == 1) == collapse
            counts["collapse_checks"] += 1

        direct_pairs = Counter(((u + v) * (u + v)) % p
                               for u in range(1, p) for v in range(1, p))
        assert direct_pairs == unconditional
        expected_unconditional = {0: p - 1}
        expected_unconditional.update({y: 2 * (p - 2)
                                       for y in range(1, p) if chi(y, p) == 1})
        assert direct_pairs == Counter(expected_unconditional)

        measured_information = entropy(unconditional) - conditional_entropy_sum / (p - 1)
        t = (p - 2) / (p - 1)
        predicted_information = t * (1 - log2(t))
        error = abs(measured_information - predicted_information)
        max_error = max(max_error, error)
        assert error < 1e-12
        assert 1 - 1e-12 <= measured_information < 1.062
        counts["mutual_information_checks"] += 1
        information.append({"prime": p, "mutual_information_bits": measured_information})

    for primes in CRT_PRIME_LISTS:
        modulus = prod(primes)
        units = [u for u in range(1, modulus) if gcd(u, modulus) == 1]
        conditional_entropy_sum = 0.0
        unconditional = Counter()
        for r in units:
            direct = Counter(pow((u + r * pow(u, -1, modulus)) % modulus, 2, modulus)
                             for u in units)
            components = [field_counter(p, r % p) for p in primes]
            assert len(direct) == prod(len(component) for component in components)
            assert len(direct) * 4 ** len(primes) >= len(units)
            if min(primes) >= 7:
                assert len(direct) >= 2 ** len(primes)
            assert max(direct.values()) <= 4 ** len(primes)
            counts["crt_product_classes"] += 1

            for y in range(modulus):
                membership = all(y % p in component for p, component in zip(primes, components))
                assert membership == (y in direct)
                expected_multiplicity = prod(component.get(y % p, 0)
                                             for p, component in zip(primes, components))
                assert direct.get(y, 0) == expected_multiplicity
                counts["crt_membership_and_multiplicity_checks"] += 1

            measured_entropy = entropy(direct)
            predicted_entropy = sum(entropy(component) for component in components)
            error = abs(measured_entropy - predicted_entropy)
            max_error = max(max_error, error)
            assert error < 1e-12
            assert measured_entropy + 1e-12 >= log2(len(units)) - 2 * len(primes)
            conditional_entropy_sum += measured_entropy
            unconditional.update(direct)
            counts["crt_entropy_checks"] += 1

        measured_information = entropy(unconditional) - conditional_entropy_sum / len(units)
        predicted_information = sum(((p - 2) / (p - 1)) * (1 - log2((p - 2) / (p - 1)))
                                    for p in primes)
        error = abs(measured_information - predicted_information)
        max_error = max(max_error, error)
        assert error < 1e-12
        counts["crt_information_additivity_checks"] += 1
        crt_results.append({"primes": list(primes), "modulus": modulus,
                            "unit_count": len(units),
                            "mutual_information_bits": measured_information})

    result = {
        "status": "all_checks_passed",
        "scope": "fixed small finite fields and supplied squarefree CRT products",
        "prime_fields": list(PRIMES),
        "counts": dict(sorted(counts.items())),
        "maximum_entropy_numerical_error": max_error,
        "information_by_prime": information,
        "crt_examples": crt_results,
        "interpretation": "A residue-model theorem, not a lower bound for integer factoring."
    }
    output_path = Path(__file__).with_name("residue_observation_results.json")
    output_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
