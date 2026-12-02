#!/usr/bin/env python3
"""Bounded independent checks of generic compression and declared-cost identities.

This is not an arithmetic search, factoring benchmark, or timing experiment.
The checks compare direct finite enumeration with alternative representations;
they complement, and do not replace, the universal Lean proofs. Only this
script's two named receipts are written.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import itertools
import json
from pathlib import Path
import random
import sys


HERE = Path(__file__).resolve().parent
PERIOD_SEED = 20261202
WEIGHTED_SEED = 12000
REUSE_SEED = 20261203
MASKS = tuple(range(1, 16, 2))
SCHEMES = ("unit", "affine_mod_7", "product_mod_11")


def accepts(mask: int, candidate: int) -> bool:
    return bool(mask & (1 << candidate))


def stable_distinct(values):
    return tuple(dict.fromkeys(values))


def cached_filter(mapping, mask, candidates):
    """Evaluate one representative per image, then lift in original order."""
    cache = {}
    calls = 0
    for candidate in candidates:
        representative = mapping[candidate]
        if representative not in cache:
            cache[representative] = accepts(mask, representative)
            calls += 1
    output = tuple(x for x in candidates if cache[mapping[x]])
    return output, calls, tuple(cache)


def check_representatives():
    universe = tuple(range(4))
    domains = (universe, (0, 1, 2, 3, 1, 0))
    weight_vectors = ((1, 1, 1, 1), (0, 1, 2, 3), (1000, 0, 2, 0))
    idempotent_maps = compatible_pairs = cases = 0
    saved_calls = 0
    closed_weight_cases = 0
    distinct_cost_configurations = set()
    for mapping in itertools.product(universe, repeat=len(universe)):
        if not all(mapping[mapping[x]] == mapping[x] for x in universe):
            continue
        idempotent_maps += 1
        for mask in range(16):
            compatible = all(
                mapping[x] != mapping[y] or accepts(mask, x) == accepts(mask, y)
                for x, y in itertools.product(universe, repeat=2)
            )
            if not compatible:
                continue
            compatible_pairs += 1
            for domain in domains:
                direct = tuple(x for x in domain if accepts(mask, x))
                lifted, calls, representatives = cached_filter(mapping, mask, domain)
                assert lifted == direct
                assert representatives == stable_distinct(mapping[x] for x in domain)
                assert all(mapping[r] == r for r in representatives)
                assert calls == len(representatives) <= len(domain)
                assert all(r in domain for r in representatives)
                for weights in weight_vectors:
                    cached_work = sum(weights[r] for r in representatives)
                    direct_work = sum(weights[x] for x in domain)
                    assert cached_work <= direct_work
                    closed_weight_cases += 1
                    distinct_cost_configurations.add((mapping, domain, weights))
                saved_calls += len(domain) - calls
                cases += 1
    assert (idempotent_maps, compatible_pairs, cases) == (41, 216, 432)
    assert closed_weight_cases == 1296 and len(distinct_cost_configurations) == 246

    incompatible_map, incompatible_mask, domain = (0, 0), 2, (0, 1)
    direct = tuple(x for x in domain if accepts(incompatible_mask, x))
    lifted, calls, _ = cached_filter(incompatible_map, incompatible_mask, domain)
    assert direct == (1,) and lifted == () and calls == 1
    assert incompatible_map[0] == incompatible_map[1]
    assert accepts(incompatible_mask, 0) != accepts(incompatible_mask, 1)

    outside_map, outside_domain, outside_weights = (0, 0, 0), (1, 2), (1000, 1, 1)
    outside_mask = 7  # The predicate accepts every label in this three-point universe.
    outside_direct = tuple(x for x in outside_domain if accepts(outside_mask, x))
    outside_lifted, outside_calls, outside_representatives = cached_filter(
        outside_map, outside_mask, outside_domain)
    outside_direct_work = sum(outside_weights[x] for x in outside_domain)
    outside_cached_work = sum(outside_weights[r] for r in outside_representatives)
    assert all(outside_map[outside_map[x]] == outside_map[x] for x in range(3))
    assert all(accepts(outside_mask, x) for x in range(3))
    assert outside_direct == outside_lifted == (1, 2)
    assert outside_representatives == (0,) and 0 not in outside_domain
    assert len(outside_domain) == 2 and outside_calls == 1
    assert outside_direct_work == 2 and outside_cached_work == 1000
    return {
        "all_maps_considered": 4 ** 4,
        "idempotent_maps": idempotent_maps,
        "all_boolean_tables_per_idempotent_map": 16,
        "compatible_map_table_pairs": compatible_pairs,
        "exact_list_equality_cases": cases,
        "total_predicate_calls_saved_across_cases": saved_calls,
        "bounds": {"universe": [0, 1, 2, 3], "map_range": [0, 1, 2, 3],
                   "domains": [list(d) for d in domains]},
        "closed_weight_checks": {
            "cases": closed_weight_cases,
            "distinct_map_domain_weight_configurations": len(distinct_cost_configurations),
            "weight_vectors": [list(weights) for weights in weight_vectors],
            "domain_condition": "Every representative label belongs to the original input domain.",
            "multiplicity": "Each representative is charged once; original repeated occurrences are charged separately.",
            "case_semantics": "Three vectors for every existing compatible map/table/domain case; cost does not depend on the Boolean table.",
        },
        "outside_weight_counterexample": {
            "map": list(outside_map), "domain": list(outside_domain),
            "table_mask": outside_mask, "predicate": "always true",
            "weight_vector": list(outside_weights),
            "representatives": list(outside_representatives),
            "direct_output": list(outside_direct), "cached_output": list(outside_lifted),
            "direct_calls": len(outside_domain), "cached_calls": outside_calls,
            "direct_work": outside_direct_work, "cached_work": outside_cached_work,
            "interpretation": "Exact reconstruction and fewer calls need not reduce weighted work when representatives lie outside the input.",
        },
        "incompatible_counterexample": {
            "map": list(incompatible_map), "table_mask": incompatible_mask,
            "domain": list(domain), "direct_output": list(direct),
            "cached_output": list(lifted), "lost_candidate": 1,
            "interpretation": "Expected failure when fibre compatibility is omitted.",
        },
    }


def periodic_cached(block, count):
    """Charge each accessed residue once, including the count < period edge."""
    period = len(block)
    cache = {}
    calls = 0
    for residue in range(min(count, period)):
        cache[residue] = block[residue]
        calls += 1
    quotient, remainder = divmod(count, period)
    total = quotient * sum(cache.values()) if quotient else 0
    total += sum(cache[residue] for residue in range(remainder))
    return total, calls


def check_periods():
    binary_cases = short_binary_cases = 0
    for period in range(1, 7):
        for block in itertools.product((0, 1), repeat=period):
            for count in range(51):
                direct = sum(block[i % period] for i in range(count))
                quotient, remainder = divmod(count, period)
                formula = quotient * sum(block) + sum(block[:remainder])
                cached, calls = periodic_cached(block, count)
                assert direct == formula == cached
                assert calls == min(count, period)
                short_binary_cases += int(count < period)
                binary_cases += 1
    assert binary_cases == 6426

    rng = random.Random(PERIOD_SEED)
    natural_cases = 3000
    short_natural_cases = 0
    for _ in range(natural_cases):
        period = rng.randint(1, 12)
        block = tuple(rng.randint(0, 30) for _ in range(period))
        count = rng.randint(0, 200)
        direct = sum(block[i % period] for i in range(count))
        quotient, remainder = divmod(count, period)
        formula = quotient * sum(block) + sum(block[:remainder])
        cached, calls = periodic_cached(block, count)
        assert direct == formula == cached
        assert calls == min(count, period)
        short_natural_cases += int(count < period)

    example_block, example_count = (1, 0, 1, 0, 0, 1, 0), 1000
    example_total, example_calls = periodic_cached(example_block, example_count)
    assert sum(example_block[i % 7] for i in range(example_count)) == example_total == 429
    assert example_calls == 7
    return {
        "exhaustive_binary_cases": binary_cases,
        "binary_short_prefix_cases": short_binary_cases,
        "binary_bounds": {"period_length_inclusive": [1, 6], "entries": [0, 1],
                          "prefix_length_inclusive": [0, 50]},
        "seeded_natural_cases": natural_cases,
        "natural_short_prefix_cases": short_natural_cases,
        "natural_seed": PERIOD_SEED,
        "natural_bounds": {"period_length_inclusive": [1, 12],
                           "entry_inclusive": [0, 30], "prefix_length_inclusive": [0, 200]},
        "cached_calls_identity": "min(prefix_length, period_length)",
        "example": {"period": list(example_block), "prefix_length": example_count,
                    "count": example_total, "direct_calls": example_count,
                    "cached_calls": example_calls},
    }


def weight(key, candidate):
    scheme, mask = key
    if scheme == "unit":
        return 1
    if scheme == "affine_mod_7":
        return (mask + 3 * candidate) % 7
    if scheme == "product_mod_11":
        return mask * (candidate + 1) % 11
    raise ValueError(f"Unknown cost scheme: {scheme}")


@dataclass(frozen=True)
class WeightedResult:
    output: tuple[int, ...]
    calls: int
    work: int


def weighted_pipeline(sequence, candidates):
    survivors, calls, work = tuple(candidates), 0, 0
    for key in sequence:
        retained = []
        for candidate in survivors:
            calls += 1
            work += weight(key, candidate)
            if accepts(key[1], candidate):
                retained.append(candidate)
        survivors = tuple(retained)
    return WeightedResult(survivors, calls, work)


def check_weights():
    domains = ((0, 1, 2, 3), (0, 1, 2, 3, 1))
    dedup_cases = strict_work_cases = strict_calls_cases = 0
    for scheme in SCHEMES:
        for domain in domains:
            for length in range(5):
                for masks in itertools.product(MASKS, repeat=length):
                    sequence = tuple((scheme, mask) for mask in masks)
                    original = weighted_pipeline(sequence, domain)
                    shared = weighted_pipeline(stable_distinct(sequence), domain)
                    assert shared.output == original.output
                    assert shared.calls <= original.calls and shared.work <= original.work
                    assert 0 in shared.output
                    strict_work_cases += int(shared.work < original.work)
                    strict_calls_cases += int(shared.calls < original.calls)
                    dedup_cases += 1
    assert dedup_cases == 28086

    rng = random.Random(WEIGHTED_SEED)
    all_keys = tuple(itertools.product(SCHEMES, MASKS))
    trials, eligible, skipped, strict_savings, zero_savings = 12000, 0, 0, 0, 0
    for _ in range(trials):
        domain = rng.choice(domains)
        prefix = tuple(rng.choice(all_keys) for _ in range(rng.randint(0, 6)))
        suffix = tuple(rng.choice(all_keys) for _ in range(rng.randint(0, 6)))
        extra = rng.choice(all_keys)
        prefix_result = weighted_pipeline(prefix, domain)
        if not all(accepts(extra[1], x) for x in prefix_result.output):
            skipped += 1
            continue
        original = weighted_pipeline(prefix + (extra,) + suffix, domain)
        reduced = weighted_pipeline(prefix + suffix, domain)
        saving = sum(weight(extra, x) for x in prefix_result.output)
        assert original.output == reduced.output
        assert original.work == reduced.work + saving
        assert original.calls == reduced.calls + len(prefix_result.output)
        assert (reduced.work < original.work) == (saving > 0)
        eligible += 1
        strict_savings += int(saving > 0)
        zero_savings += int(saving == 0)
    assert eligible + skipped == trials and eligible > 0

    prefix, extra, suffix = (("unit", 1),), ("affine_mod_7", 7), (("product_mod_11", 15),)
    zero_domain = domains[1]
    survivors = weighted_pipeline(prefix, zero_domain).output
    original = weighted_pipeline(prefix + (extra,) + suffix, zero_domain)
    reduced = weighted_pipeline(prefix + suffix, zero_domain)
    assert survivors == (0,) and weight(extra, 0) == 0
    assert original.output == reduced.output == (0,)
    assert original.work == reduced.work == 9 and original.calls == reduced.calls + 1
    return {
        "exhaustive_stable_deduplication_cases": dedup_cases,
        "strict_work_reduction_cases": strict_work_cases,
        "strict_call_reduction_cases": strict_calls_cases,
        "exhaustive_bounds": {"masks": list(MASKS), "sequence_length_inclusive": [0, 4],
                              "domains": [list(d) for d in domains]},
        "weight_schemes": {"unit": "1", "affine_mod_7": "(mask + 3*x) % 7",
                           "product_mod_11": "mask*(x+1) % 11"},
        "key_semantics": "A full key is (scheme, mask), determining both predicate and weight.",
        "random_seed": WEIGHTED_SEED,
        "random_trials": trials,
        "conditional_redundant_cases_checked": eligible,
        "nonredundant_trials_skipped": skipped,
        "strict_redundant_savings_cases": strict_savings,
        "zero_redundant_savings_cases": zero_savings,
        "random_bounds": {"prefix_length_inclusive": [0, 6], "suffix_length_inclusive": [0, 6],
                          "keys": "all 24 (scheme, odd mask) pairs", "domains": [list(d) for d in domains]},
        "zero_weight_example": {"prefix": prefix, "extra": extra, "suffix": suffix,
                                "domain": zero_domain, "prefix_survivors": survivors,
                                "extra_weight_sum": 0, "original_work": original.work,
                                "reduced_work": reduced.work, "original_calls": original.calls,
                                "reduced_calls": reduced.calls},
    }


def check_reuse():
    common, alt_per_query = 7, 9
    uniform_cases = strict_cases = equality_cases = threshold_witnesses = 0
    for overhead, saving in itertools.product(range(41), range(1, 13)):
        for count in range(31):
            baseline = common + sum(alt_per_query + saving for _ in range(count))
            alternative = common + overhead + sum(alt_per_query for _ in range(count))
            assert alternative + count * saving == baseline + overhead
            assert (alternative < baseline) == (overhead < count * saving)
            assert (alternative <= baseline) == (overhead <= count * saving)
            assert (alternative < baseline) == (overhead // saving < count)
            strict_cases += int(alternative < baseline)
            equality_cases += int(alternative == baseline)
            uniform_cases += 1
        first_profitable = overhead // saving + 1
        def total_difference(n):
            return (common + overhead + n * alt_per_query) - (common + n * (alt_per_query + saving))
        assert total_difference(first_profitable) < 0
        assert total_difference(first_profitable - 1) >= 0
        threshold_witnesses += 1
    assert uniform_cases == 15252 and threshold_witnesses == 492

    rng = random.Random(REUSE_SEED)
    heterogeneous_cases = 3000
    for _ in range(heterogeneous_cases):
        count, overhead = rng.randint(0, 30), rng.randint(0, 40)
        alternatives = [rng.randint(0, 30) for _ in range(count)]
        savings = [rng.randint(0, 12) for _ in range(count)]
        baselines = [alt + saved for alt, saved in zip(alternatives, savings)]
        assert sum(baselines) == sum(alternatives) + sum(savings)
        baseline_total = common + sum(baselines)
        alternative_total = common + overhead + sum(alternatives)
        assert alternative_total + sum(savings) == baseline_total + overhead
        assert (alternative_total < baseline_total) == (overhead < sum(savings))
        assert (alternative_total <= baseline_total) == (overhead <= sum(savings))
        split = rng.randint(0, count)
        left, right = alternatives[:split], alternatives[split:]
        assert common + sum(left + right) + common == (common + sum(left)) + (common + sum(right))
    return {
        "uniform_comparison_cases": uniform_cases,
        "strict_improvement_cases": strict_cases,
        "equal_total_cases": equality_cases,
        "first_profitable_threshold_witnesses": threshold_witnesses,
        "uniform_bounds": {"common_build": common, "alternative_per_query": alt_per_query,
                           "overhead_inclusive": [0, 40], "saving_inclusive": [1, 12],
                           "query_count_inclusive": [0, 30],
                           "threshold_witness_query_count_inclusive": [0, 41]},
        "heterogeneous_cases": heterogeneous_cases,
        "heterogeneous_seed": REUSE_SEED,
        "heterogeneous_bounds": {"length_inclusive": [0, 30], "overhead_inclusive": [0, 40],
                                 "alternative_charge_inclusive": [0, 30],
                                 "saving_inclusive": [0, 12], "common_build": common,
                                 "split_index": "0 through array length, inclusive"},
        "resource_semantics": "Supplied nonnegative charges; build is paid even for zero queries.",
    }


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: these independent checks require Python assertions.")
    result = {
        "status": "passed",
        "scope": "Bounded generic compression and declared-cost identities; not a factoring benchmark or real-time cost measurement.",
        "proof_status": "Finite checks only; the universal statements require the separate Lean proofs.",
        "python_version": sys.version.split()[0],
        "seeds": {"natural_periods": PERIOD_SEED, "weighted_redundancy": WEIGHTED_SEED,
                  "heterogeneous_reuse": REUSE_SEED},
        "representative_cache": check_representatives(),
        "periodic_sums": check_periods(),
        "weighted_pipelines": check_weights(),
        "reuse_accounting": check_reuse(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    rendered = json.dumps(result, indent=2) + "\n"
    receipts = HERE / "receipts"
    receipts.mkdir(exist_ok=True)
    (receipts / "compression-checks.json").write_text(rendered)
    (receipts / "compression-output.txt").write_text(
        "$ python3 projects/generalized-sieve/compression_checks.py\n" + rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
