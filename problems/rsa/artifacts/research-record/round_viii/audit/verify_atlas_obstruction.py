"""Bounded checks of one supplied-component counting certificate.

This file has fixed small test data only: b=2,...,10 and 1<=Q<=2^(b-1).
It does not accept target integers, search for factors, or recover keys.
All comparisons use integer powers and bit lengths, without floats.
"""

import json
from pathlib import Path


def check_fixed_family():
    checked = 0
    rows = []
    largest_power_bits = 0
    for b in range(2, 11):
        component = (1 << b) - 1
        threshold = component
        q_max = 1 << (b - 1)
        for resolution in range(1, q_max + 1):
            component_power = component**resolution
            twice_threshold_power = (2 * threshold + 1)**resolution
            weight = component_power.bit_length() - 1
            cutoff = twice_threshold_power.bit_length() - 1 - resolution
            expected = b * resolution - 1
            assert weight == cutoff == expected
            supplied_weights = (0, weight)
            lower = sum(w <= cutoff - 1 for w in supplied_weights)
            upper = sum(w <= cutoff for w in supplied_weights)
            exact_count = sum(x <= threshold for x in (1, component))
            assert (lower, upper, exact_count) == (1, 2, 2)
            largest_power_bits = max(
                largest_power_bits,
                component_power.bit_length(),
                twice_threshold_power.bit_length(),
            )
            checked += 1
        rows.append(
            {
                "component_bits": b,
                "component_and_threshold": component,
                "largest_checked_resolution": q_max,
                "bracket_at_every_checked_resolution": [1, 2],
                "exact_count": 2,
            }
        )
    return {
        "status": "passed",
        "fixed_certificate_cases": checked,
        "largest_materialized_integer_bits": largest_power_bits,
        "rows": rows,
        "scope": "One supplied-component finite counting family only.",
        "interpretation": (
            "Theorem 1 proves all b>=2 analytically. These checks cover "
            "every integer resolution in the stated bounded ranges. "
            "The exact count is trivial; this tests the certificate limitation."
        ),
    }


if __name__ == "__main__":
    result = check_fixed_family()
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
