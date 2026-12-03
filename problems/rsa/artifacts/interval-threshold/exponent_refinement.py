"""Synthetic checks for power-GCD refinement after a saturated exponent."""

import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import combinations
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from random import Random
from time import perf_counter


def primes_through(bound: int) -> list[int]:
    return [n for n in range(2, bound + 1) if all(n % d for d in range(2, isqrt(n) + 1))]


def exponent_schedule(bound: int) -> list[int]:
    """Prime factors, with multiplicity, of lcm(1, ..., bound)."""
    schedule = []
    for prime in primes_through(bound):
        power = prime
        while power <= bound:
            schedule.append(prime)
            power *= prime
    return schedule


def power_gcd(n: int, base: int, exponent: int) -> int:
    return gcd(n, pow(base, exponent, n) - 1)


def refine(n: int, base: int, exponent: int, schedule: list[int]) -> tuple[int | None, int]:
    """Run after the check power_gcd(n, base, exponent) == n.

    Each element of schedule is a prime factor of the starting exponent with
    its listed multiplicity. A subsequence implements a restricted control.
    """
    for calls, prime in enumerate(schedule, 1):
        trial = exponent // prime
        result = power_gcd(n, base, trial)
        if result == n:
            exponent = trial
        elif result > 1:
            return result, calls
    return None, len(schedule)


def local_order(base: int, prime: int, small_primes: list[int]) -> int:
    """Witness-only order check for small prime inputs."""
    order = prime - 1
    for divisor in small_primes:
        if divisor > order:
            break
        while order % divisor == 0 and pow(base, order // divisor, prime) == 1:
            order //= divisor
    return order


def check_small() -> list[dict]:
    small_primes = primes_through(509)
    odd_primes = small_primes[1:]
    pairs = list(combinations(odd_primes, 2))
    orders = {prime: local_order(2, prime, small_primes) for prime in odd_primes}
    # Check minimality independently on the small fixtures.
    for prime, order in orders.items():
        assert next(k for k in range(1, prime) if pow(2, k, prime) == 1) == order
    report = []
    for bound in (16, 32, 64, 128):
        schedule = exponent_schedule(bound)
        exponent = prod(schedule)
        assert exponent == lcm(*range(1, bound + 1))
        two_only = [prime for prime in schedule if prime == 2]
        counts: Counter[str] = Counter()
        witness = None
        for p, q in pairs:
            n = p * q
            stage = power_gcd(n, 2, exponent)
            if stage == 1:
                counts["empty_stage"] += 1
                continue
            if stage != n:
                assert stage in (p, q)
                counts["one_shot_factors"] += 1
                continue
            counts["saturated_stage"] += 1
            split, calls = refine(n, 2, exponent, schedule)
            control, _ = refine(n, 2, exponent, two_only)
            counts["refinement_probes"] += calls
            assert (split is None) == (orders[p] == orders[q])
            if split is not None:
                assert split in (p, q)
                counts["recovered_saturated"] += 1
            if control is not None:
                assert control in (p, q) and split is not None
                counts["recovered_by_2_only"] += 1
            elif split is not None and witness is None:
                witness = {"n": n, "orders": [orders[p], orders[q]], "factor": split}
        report.append({
            "bound": bound, "pairs": len(pairs), "exponent_bits": exponent.bit_length(),
            "exponent_prime_factors": len(schedule), **counts,
            "first_example_missed_by_2_only": witness,
        })
    return report


def build_smooth_prime(bits: int, pool: list[int], rng: Random, forbidden: int = 0) -> tuple[int, int]:
    from sympy import isprime

    low, high = 3 * (1 << (bits - 2)), 1 << bits
    small = [p for p in pool if p < 70 and p != forbidden]
    choices = [p for p in pool if p >= 70 and p != forbidden]
    tail_choices = [1, *choices]
    for attempt in range(1, 30_001):
        partial = 2 * prod(small)
        used = set()
        while partial * choices[-1] < low and len(used) < len(choices):
            prime = rng.choice(choices)
            if prime not in used:
                partial *= prime
                used.add(prime)
        begin = bisect_left(tail_choices, (low - 1 + partial - 1) // partial)
        end = bisect_right(tail_choices, (high - 2) // partial)
        tails = [p for p in tail_choices[begin:end] if p not in used]
        if tails:
            candidate = partial * rng.choice(tails) + 1
            if isprime(candidate):
                return candidate, attempt
    raise RuntimeError("the bounded synthetic prime search did not find a candidate")


def prime_certificate(candidate: int, small_primes: set[int]) -> list[tuple[int, int]]:
    """Find Pocklington witnesses on distinct primes dividing candidate - 1."""
    witnesses = []
    factored_part = 1
    fermat = {}
    exponent = candidate - 1
    for prime in sorted(small_primes, reverse=True):
        if exponent % prime:
            continue
        for base in range(2, 65):
            if base not in fermat:
                fermat[base] = pow(base, exponent, candidate) == 1
            if fermat[base] and power_gcd(candidate, base, exponent // prime) == 1:
                witnesses.append((prime, base))
                factored_part *= prime
                break
        if factored_part * factored_part > candidate:
            return witnesses
    raise RuntimeError("the bounded Pocklington witness search did not certify the candidate")


def verify_prime_certificate(candidate: int, witnesses: list, small_primes: set[int]) -> None:
    exponent = candidate - 1
    chosen = {r for r, _ in witnesses}
    assert len(chosen) == len(witnesses) and chosen <= small_primes
    factored_part = prod(chosen)
    assert exponent % factored_part == 0 and factored_part * factored_part > candidate
    for base in {a for _, a in witnesses}:
        assert pow(base, exponent, candidate) == 1
    for prime, base in witnesses:
        assert power_gcd(candidate, base, exponent // prime) == 1


def replay_large(receipt: dict) -> dict:
    n = int(receipt["modulus_hex"], 16)
    schedule = exponent_schedule(receipt["bound"])
    exponent = prod(schedule)
    assert power_gcd(n, 2, exponent) == n
    started = perf_counter()
    split, calls = refine(n, 2, exponent, schedule)
    elapsed = perf_counter() - started
    assert split is not None and 1 < split < n and n % split == 0
    assert calls == receipt["all_prime_refinement_probes"]
    expected = {int(entry["value_hex"], 16) for entry in receipt["prime_certificates"]}
    assert {split, n // split} == expected
    for entry in receipt["prime_certificates"]:
        verify_prime_certificate(int(entry["value_hex"], 16), entry["witnesses"], set(schedule))
    return {"input_bits": n.bit_length(), "refinement_probes": calls, "refinement_seconds": elapsed}


def check_large(bits: int) -> dict:
    bound = 4096
    schedule = exponent_schedule(bound)
    exponent = prod(schedule)
    rng = Random(712903)
    pool = [p for p in primes_through(bound) if p % 4 == 1]
    p, p_tries = build_smooth_prime(bits, pool, rng)
    q, q_tries = build_smooth_prime(bits, pool, rng, forbidden=73)
    n = p * q
    assert p != q and n.bit_length() == 2 * bits
    assert exponent % (p - 1) == exponent % (q - 1) == 0
    started = perf_counter()
    assert power_gcd(n, 2, exponent) == n
    split, calls = refine(n, 2, exponent, schedule)
    seconds = perf_counter() - started
    control, control_calls = refine(n, 2, exponent, [r for r in schedule if r == 2])
    assert split in (p, q)
    assert control is None
    small_primes = set(schedule)
    certificates = []
    for prime in sorted((p, q)):
        witnesses = prime_certificate(prime, small_primes)
        verify_prime_certificate(prime, witnesses, small_primes)
        certificates.append({"value_hex": hex(prime), "witnesses": witnesses})
    return {
        "input_bits": n.bit_length(), "bound": bound, "exponent_bits": exponent.bit_length(),
        "exponent_prime_factors": len(schedule), "generation_attempts": [p_tries, q_tries],
        "ordinary_stage": "saturated", "all_prime_refinement_probes": calls,
        "two_only_refinement_probes": control_calls, "recovered": True, "two_only_recovered": False,
        "search_seconds_excluding_generation_and_exponent_schedule": seconds,
        "modulus_hex": hex(n), "prime_certificates": certificates,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--large-factor-bits", type=int, choices=(64, 256, 1024, 2048))
    group.add_argument("--replay", type=Path)
    args = parser.parse_args()
    if args.replay:
        receipt = json.loads(args.replay.read_text())["structured_large"]
        print(json.dumps(replay_large(receipt), indent=2))
        return
    result = {"small": check_small()}
    if args.large_factor_bits:
        result["structured_large"] = check_large(args.large_factor_bits)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
