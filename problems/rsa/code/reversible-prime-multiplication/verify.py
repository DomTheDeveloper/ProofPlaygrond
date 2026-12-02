"""Exhaustive educational checks for finite reversible prime multiplication.

Byline: Dom the Developer.
Fixed scope: factor widths 2 through 8 only (at most 16 register bits).
This checks explicitly enumerated permutations; it is not a large-input solver.
Run with Python 3; --output selects the JSON result file.
"""

from math import isqrt
from pathlib import Path
import json
import argparse


def small_primes(bound):
    return [
        p for p in range(2, bound)
        if all(p % d for d in range(2, isqrt(p) + 1))
    ]


def verify_width(k):
    if not 2 <= k <= 8:
        raise ValueError("This bounded verification supports widths 2 through 8.")
    base = 1 << k
    state_count = base * base
    primes = small_primes(base)
    prescribed = {
        base * p + q: p * q
        for i, p in enumerate(primes)
        for q in primes[:i]
    }
    outputs = set(prescribed.values())
    assert len(outputs) == len(prescribed)
    heads = sorted(set(prescribed) - outputs)
    permutation = list(range(state_count))
    cycles = []
    for head in heads:
        current = head
        chain = [current]
        while current in prescribed:
            successor = prescribed[current]
            assert successor < current
            permutation[current] = successor
            current = successor
            chain.append(current)
        permutation[current] = head
        cycles.append(chain)

    assert sum(len(cycle) - 1 for cycle in cycles) == len(prescribed)
    assert len(set(permutation)) == state_count
    inverse = [0] * state_count
    for source, target in enumerate(permutation):
        inverse[target] = source
    assert all(inverse[permutation[x]] == x for x in range(state_count))
    assert all(permutation[inverse[x]] == x for x in range(state_count))
    for source, target in prescribed.items():
        assert permutation[source] == target
        assert inverse[target] == source
        p, q = divmod(source, base)
        assert divmod(inverse[p * q], base) == (p, q)

    # ceil(log2(k)) for positive integer k.
    ceil_log_k = (k - 1).bit_length()
    cycle_bound = k + ceil_log_k + 1
    assert all(len(cycle) <= cycle_bound for cycle in cycles)

    # A cycle with m prescribed edges has sign (-1)^m.
    odd_parity = len(prescribed) % 2
    repaired = permutation.copy()
    assert repaired[0] == 0 and repaired[1] == 1
    if odd_parity:
        repaired[0], repaired[1] = repaired[1], repaired[0]
    assert len(set(repaired)) == state_count
    assert all(repaired[source] == target for source, target in prescribed.items())
    assert (len(prescribed) + odd_parity) % 2 == 0

    if k == 5:
        assert prescribed[947] == 551
        assert prescribed[551] == 119
        assert permutation[119] == 947

    return {
        "factor_width_bits": k,
        "register_width_bits": 2 * k,
        "register_states_checked": state_count,
        "primes_below_base": len(primes),
        "valid_ordered_pairs_checked": len(prescribed),
        "nontrivial_cycles_before_parity_repair": len(cycles),
        "maximum_cycle_length_before_parity_repair": max(map(len, cycles)),
        "proved_cycle_length_bound": cycle_bound,
        "all_checks_passed": True,
    }


def main():
    rows = [verify_width(k) for k in range(2, 9)]

    # One Toffoli gate on the same four bits: controls 2 and 1, target 3.
    def base_gate(x):
        return x ^ 8 if x & 6 == 6 else x

    assert all(base_gate(base_gate(x)) == x for x in range(16))
    assert base_gate(14) == 6 and base_gate(6) == 14
    result = {
        "byline": "Dom the Developer",
        "scope": "Exhaustive finite permutations; factor widths 2 through 8",
        "widths": rows,
        "total_register_states_checked": sum(r["register_states_checked"] for r in rows),
        "total_valid_pair_instances_checked": sum(r["valid_ordered_pairs_checked"] for r in rows),
        "two_bit_toffoli_checks_passed": True,
        "two_bit_toffoli_nontrivial_swaps": [[6, 14], [7, 15]],
        "five_bit_example_cycle": [947, 551, 119, 947],
        "all_checks_passed": True,
        "performance_claim": "None; the permutations are constructed by finite enumeration.",
    }
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_suffix(".json"))
    destination = parser.parse_args().output
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
