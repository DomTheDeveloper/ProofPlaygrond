#!/usr/bin/env python3
"""Bounded checks of interval identities and their information limits.

These enumerate short Boolean blocks and supplied small prime fields. They
do not factor inputs, recover cryptographic keys, or measure algorithm speed.
The direct reference counts enumerate the actual interval independently of
the cycle/remainder formula. The Lean files supply the universal proofs.
"""

from __future__ import annotations

from collections import defaultdict
import hashlib
from itertools import product
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def check_boolean_blocks() -> dict:
    blocks = prefix_checks = interval_checks = flip_checks = 0
    attained = defaultdict(set)
    for modulus in range(1, 8):
        for block in product((0, 1), repeat=modulus):
            blocks += 1
            total = sum(block)
            # Two full cycles and every possible endpoint near their boundary.
            endpoint_limit = 2 * modulus + 1
            direct_prefix = [sum(block[x % modulus] for x in range(n))
                             for n in range(endpoint_limit + 1)]
            for n, observed in enumerate(direct_prefix):
                quotient, remainder = divmod(n, modulus)
                assert observed == quotient * total + sum(block[:remainder])
                prefix_checks += 1
            for a in range(endpoint_limit + 1):
                for b in range(a, endpoint_limit + 1):
                    direct = sum(block[x % modulus] for x in range(a, b))
                    assert direct == direct_prefix[b] - direct_prefix[a]
                    interval_checks += 1
            for remainder in range(modulus + 1):
                observed = sum(block[:remainder])
                lower = max(0, remainder - (modulus - total))
                upper = min(remainder, total)
                assert lower <= observed <= upper
                attained[modulus, total, remainder].add(observed)
            # Every coordinate affects exact count. This checks the flip
            # arithmetic, not the universal adaptive-tree theorem itself.
            for coordinate in range(modulus):
                flipped = list(block)
                flipped[coordinate] = 1 - flipped[coordinate]
                assert sum(flipped) != total
                assert all(flipped[i] == block[i]
                           for i in range(modulus) if i != coordinate)
                flip_checks += 1
    for (modulus, total, remainder), values in attained.items():
        lower = max(0, remainder - (modulus - total))
        upper = min(remainder, total)
        assert values == set(range(lower, upper + 1))
    return {
        "period_range": [1, 7],
        "all_boolean_blocks": blocks,
        "prefix_identity_checks": prefix_checks,
        "ordered_interval_identity_checks": interval_checks,
        "all_count_bound_triples": len(attained),
        "count_bound_status": "Every integer between the sharp lower and upper bounds was attained.",
        "single_coordinate_flip_checks": flip_checks,
        "adaptive_query_status": "Universally proved in OracleCount.lean; not inferred from these finite flip checks.",
    }


def check_incomplete_characters() -> dict:
    primes = (3, 5, 7, 11, 13)
    parameters = intervals = complete_nonzero = 0
    for p in primes:
        squares = {y * y % p for y in range(p)}
        for parameter in range(p):
            parameters += 1
            for a in range(2 * p + 1):
                for b in range(2 * p + 1):
                    accepted = character_sum = zeros = 0
                    for x in range(a, b):
                        value = (x * x - 4 * parameter) % p
                        accepted += value in squares
                        zeros += value == 0
                        character_sum += 0 if value == 0 else (1 if value in squares else -1)
                    assert 2 * accepted == max(0, b - a) + character_sum + zeros
                    assert character_sum == 2 * accepted - max(0, b - a) - zeros
                    intervals += 1
            if parameter:
                full_sum = sum(0 if (v := (x * x - 4 * parameter) % p) == 0
                               else (1 if v in squares else -1) for x in range(p))
                assert full_sum == -1
                complete_nonzero += 1
    squares = {y * y % 7 for y in range(7)}
    first = [x for x in range(7) if (x * x - 4) % 7 in squares]
    second = [x for x in range(7) if (x * x - 8) % 7 in squares]
    assert first == [1, 2, 5, 6] and second == [1, 3, 4, 6]
    assert len(first) == len(second) == 4
    assert sum(x < 3 for x in first) == 2
    assert sum(x < 3 for x in second) == 1
    return {
        "supplied_primes": list(primes),
        "parameter_range": "Every K from 0 through p-1.",
        "parameter_cases": parameters,
        "interval_endpoint_range": "All ordered pairs (a,b) with 0 <= a,b <= 2*p, including empty reversed intervals.",
        "interval_character_balance_checks": intervals,
        "complete_nonzero_character_sum_checks": complete_nonzero,
        "actual_quadratic_counterexample": {
            "prime": 7, "parameters": [1, 2],
            "accepted_sets": [first, second],
            "complete_counts": [4, 4], "prefix_length": 3, "prefix_counts": [2, 1],
        },
    }


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run without Python -O so that every check executes.")
    result = {
        "status": "passed",
        "scope": "Finite mathematical consistency checks; no factoring inputs or runtime benchmarks.",
        "checker_source": Path(__file__).name,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "boolean_blocks": check_boolean_blocks(),
        "incomplete_characters": check_incomplete_characters(),
    }
    receipts = HERE / "receipts"
    receipts.mkdir(exist_ok=True)
    (receipts / "interval-checks.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
