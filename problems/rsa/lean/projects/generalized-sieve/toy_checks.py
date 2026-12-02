#!/usr/bin/env python3
"""Bounded independent identity checks, not a factoring program or benchmark.

The universal results are Lean proofs. These small signed-integer, supplied
coordinate, and Boolean-table checks exercise alternative representations.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
import random

HERE = Path(__file__).resolve().parent
SEED = 20261201


def trace(total: int, product: int, degree: int) -> int:
    previous, current = 2, total
    for _ in range(degree):
        previous, current = current, total * current - product * previous
    return previous


def pipeline(tables, candidates):
    calls, survivors = 0, tuple(candidates)
    for table in tables:
        retained = []
        for candidate in survivors:
            calls += 1
            if table & (1 << candidate):
                retained.append(candidate)
        survivors = tuple(retained)
    return survivors, calls


def stable_distinct(values):
    return tuple(dict.fromkeys(values))


def check_floor(rng):
    signed_cases = interval_cases = lower_endpoint_exceptions = 0
    for x, d, e in itertools.product(range(-40, 41), range(1, 14), range(-30, 31)):
        gap = (x + e) // d - x // d
        assert gap == e // d + int(d <= x % d + e % d)
        assert e // d <= gap <= e // d + 1
        signed_cases += 1
        if e >= 0:
            # Every relevant multiple is in this fixed exhaustive lattice range.
            multiples = tuple(k * d for k in range(-80, 81))
            half_open = tuple(m for m in multiples if x < m <= x + e)
            closed = tuple(m for m in multiples if x <= m <= x + e)
            assert gap == len(half_open)
            assert (gap == 0) == (not half_open)
            assert (not closed) == (gap == 0 and x % d != 0)
            lower_endpoint_exceptions += int(gap == 0 and bool(closed))
            interval_cases += 1
    variable_sum_cases = 2000
    for _ in range(variable_sum_cases):
        rows = [(rng.randint(-40, 40), rng.randint(1, 13), rng.randint(-30, 30))
                for _ in range(rng.randrange(10))]
        direct = sum((x + e) // d - x // d for x, d, e in rows)
        normal = sum(e // d + int(d <= x % d + e % d) for x, d, e in rows)
        assert direct == normal
    cocycle_cases = 0
    for x, d, e, f in itertools.product(range(-10, 11), range(1, 8), range(-5, 6), range(-5, 6)):
        assert (x + e + f) // d - x // d == (
            (x + e) // d - x // d + (x + e + f) // d - (x + e) // d)
        cocycle_cases += 1
    return dict(signed_increment_cases=signed_cases, nonnegative_interval_cases=interval_cases,
                variable_denominator_sum_cases=variable_sum_cases, cocycle_cases=cocycle_cases,
                zero_gap_with_nonempty_closed_interval_cases=lower_endpoint_exceptions,
                bounds={"x": [-40, 40], "D": [1, 13], "E": [-30, 30]})


def check_normal_forms(rng):
    cases = 0
    for p, q, i, j in itertools.product(range(-8, 9), range(-8, 9), range(9), range(9)):
        direct = p ** i * q ** j + p ** j * q ** i
        normal = (p * q) ** min(i, j) * trace(p + q, p * q, abs(i - j))
        assert direct == normal
        cases += 1
    expression_cases = 2000
    for _ in range(expression_cases):
        p, q = rng.randint(-8, 8), rng.randint(-8, 8)
        terms = [(rng.randint(-4, 4), rng.randrange(2), rng.randrange(7), rng.randrange(7))
                 for _ in range(rng.randrange(10))]
        direct = normal = 0
        for coefficient, kind, lower, offset in terms:
            if kind == 0:
                direct += coefficient * p ** lower * q ** lower
                normal += coefficient * (p * q) ** lower
            else:
                upper = lower + offset + 1
                direct += coefficient * (p ** lower * q ** upper + p ** upper * q ** lower)
                normal += coefficient * (p * q) ** lower * trace(p + q, p * q, offset + 1)
        assert direct == normal
    return dict(mixed_power_cases=cases, finite_expression_cases=expression_cases,
                coordinate_bounds=[-8, 8], mixed_exponent_bounds=[0, 8],
                inputs="Both coordinates supplied; no recovery from their product attempted.")


def check_filters():
    # All eight tables preserve Good(x) := (x == 0).
    tables = tuple(range(1, 16, 2))
    prefixes = ((),) + tuple((m,) for m in tables) + tuple(itertools.product(tables, repeat=2))
    domains = ((0, 1, 2, 3), (0, 1, 2, 3, 1))
    elimination_cases = dedup_cases = strict_cases = 0
    for domain in domains:
        for prefix in prefixes:
            after_prefix, _ = pipeline(prefix, domain)
            for extra in tables:
                if not all(extra & (1 << x) for x in after_prefix):
                    continue
                for suffix in prefixes:
                    full_output, full_calls = pipeline(prefix + (extra,) + suffix, domain)
                    reduced_output, reduced_calls = pipeline(prefix + suffix, domain)
                    assert full_output == reduced_output
                    assert full_calls == reduced_calls + len(after_prefix)
                    elimination_cases += 1
        for length in range(5):
            for sequence in itertools.product(tables, repeat=length):
                old_output, old_calls = pipeline(sequence, domain)
                new_output, new_calls = pipeline(stable_distinct(sequence), domain)
                assert new_output == old_output and new_calls <= old_calls
                strict_cases += int(new_calls < old_calls)
                dedup_cases += 1
    original = pipeline((3, 7, 3, 15, 7), (0, 1, 2, 3))
    shared = pipeline(stable_distinct((3, 7, 3, 15, 7)), (0, 1, 2, 3))
    repeated = pipeline((1, 15, 1), (0, 1, 2, 3))
    first = pipeline((1, 15), (0, 1, 2, 3))
    last = pipeline((15, 1), (0, 1, 2, 3))
    assert first[0] == repeated[0] == last[0]
    assert first[1] < repeated[1] < last[1]
    return dict(exact_redundant_removal_cases=elimination_cases,
                stable_deduplication_cases=dedup_cases, strict_call_reduction_cases=strict_cases,
                domains=[list(domain) for domain in domains],
                example={"test_masks": [3, 7, 3, 15, 7], "output": list(original[0]),
                         "original_calls": original[1], "stable_distinct_calls": shared[1]},
                order_caution={"original_calls": repeated[1], "first_occurrence_calls": first[1],
                               "last_occurrence_calls": last[1]},
                cost_unit="one supplied Boolean-table predicate invocation")


def check_observations():
    cases = 0
    for modulus in range(1, 6):
        for x, y in itertools.product(range(12), repeat=2):
            same = x % modulus == y % modulus
            augmented = (x % modulus, (x % modulus) ** 3 + 2) == (
                y % modulus, (y % modulus) ** 3 + 2)
            assert same == augmented
            cases += 1
    return dict(derived_observation_fibre_cases=cases,
                scope="Only the stated observation model; no factoring hardness claim.")


def main():
    rng = random.Random(SEED)
    result = dict(status="passed", seed=SEED,
                  scope="Bounded mathematical identities and generic Boolean filters; not a factoring benchmark.",
                  floor_crossings=check_floor(rng), normal_forms=check_normal_forms(rng),
                  predicate_calls=check_filters(), observation_fibres=check_observations(),
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    output = HERE / "receipts" / "toy-checks.json"
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
