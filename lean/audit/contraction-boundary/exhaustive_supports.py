#!/usr/bin/env python3
"""Bounded, exhaustive integer audit of the contraction support boundary.

By Dom the Developer. Run to write results.json beside this file, or pass
--output PATH. Requires only Python's standard library.

Labels are bit masks Q representing subsets of Fin t. A support is a subset
of those labels. Every support is checked for 0 <= t <= 4; every set partition
of all labels is checked for 0 <= t <= 3. No factoring algorithm is run.

Exact-m and at-most-m optima here are over nonempty set-partition pieces.
Optimality for arbitrary overlapping covers requires a separate
disjointization argument and is not inferred by this experiment.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import sys
from time import perf_counter_ns

SUPPORT_T_MAX = 4
PARTITION_T_MAX = 3
KNOWN_BELL = {1: 1, 2: 2, 4: 15, 8: 4140}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def fraction(value):
    value = Fraction(value)
    return {"numerator": value.numerator, "denominator": value.denominator}


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def dimension_cost_double_sum(t, labels):
    """Independent witness recomputation, without the support-cost cache."""
    return 64**t * sum(7**(a.bit_count()+t-b.bit_count())
                      for a in labels for b in labels)


def check_all_supports(t):
    label_count = 1 << t
    support_count = 1 << label_count
    weights = [label.bit_count() for label in range(label_count)]
    row_dims = [8**t * 7**weight for weight in weights]
    col_dims = [8**t * 7**(t-weight) for weight in weights]
    unit = 448**t
    pair_terms = [64**t * 7**(t-d) * (7**d-1)**2 for d in range(t+1)]
    rows, cols, costs = [0]*support_count, [0]*support_count, [0]*support_count
    equality_count = pair_evaluations = mixed_checks = mixed_equalities = 0
    first_strict = None
    for support in range(support_count):
        if support:
            bit = support & -support
            label = bit.bit_length()-1
            previous = support ^ bit
            rows[support] = rows[previous]+row_dims[label]
            cols[support] = cols[previous]+col_dims[label]
        labels = list(indices(support))
        cost = rows[support]*cols[support]
        costs[support] = cost
        lower = unit*len(labels)**2
        slack = cost-lower
        require(slack >= 0, f"Local lower bound failed: t={t}, support={support}")
        grade_counts = {}
        for label in labels:
            grade = weights[label]
            grade_counts[grade] = grade_counts.get(grade, 0)+1
        homogeneous = len(grade_counts) <= 1
        require((slack == 0) == homogeneous,
                f"Equality characterization failed: t={t}, support={support}")
        pair_slack = sum(pair_terms[abs(weights[labels[i]]-weights[labels[j]])]
                         for i in range(len(labels)) for j in range(i+1, len(labels)))
        pair_evaluations += len(labels)*(len(labels)-1)//2
        require(slack == pair_slack,
                f"Pairwise slack identity failed: t={t}, support={support}")
        if not homogeneous:
            mixed_checks += 1
            cross_grade_pairs = (len(labels)**2-sum(c*c for c in grade_counts.values()))//2
            require(cross_grade_pairs >= len(labels)-1,
                    f"Cross-grade pair count failed: t={t}, support={support}")
            require(7*slack >= 36*unit*cross_grade_pairs,
                    f"Minimum cross-grade pair penalty failed: t={t}, support={support}")
            mixed_lower_slack = 36*unit*(len(labels)-1)
            require(7*slack >= mixed_lower_slack,
                    f"Mixed-support lower bound failed: t={t}, support={support}")
            extremal_shape = (len(grade_counts) == 2 and
                              max(grade_counts)-min(grade_counts) == 1 and
                              min(grade_counts.values()) == 1)
            require((7*slack == mixed_lower_slack) == extremal_shape,
                    f"Mixed-support equality pattern failed: t={t}, support={support}")
            mixed_equalities += 7*slack == mixed_lower_slack
        require(7*cost >= 64*unit or homogeneous,
                f"Low-cap homogeneity failed: t={t}, support={support}")
        equality_count += slack == 0
        if slack and first_strict is None:
            first_strict = {"labels": labels, "cost": cost, "local_lower_bound": lower,
                            "slack": slack, "pairwise_slack": pair_slack}
    layer_sizes = [weights.count(weight) for weight in range(t+1)]
    expected_equalities = 1+sum((1 << size)-1 for size in layer_sizes)
    require(equality_count == expected_equalities, f"Equality count mismatch at t={t}")
    expected_pairs = (label_count*(label_count-1)//2) * (
        1 << (label_count-2) if label_count >= 2 else 0)
    require(pair_evaluations == expected_pairs, f"Pair count mismatch at t={t}")
    require(costs[-1] == 4096**t, f"Full-support binomial identity failed at t={t}")
    return costs, {
        "t": t, "label_count": label_count, "supports_checked": support_count,
        "nonempty_supports_checked": support_count-1,
        "local_bound_checks": support_count, "equality_characterization_checks": support_count,
        "pairwise_identity_checks": support_count,
        "unordered_pair_terms_evaluated": pair_evaluations,
        "equality_support_count_including_empty": equality_count,
        "strict_support_count": support_count-equality_count,
        "mixed_support_quantitative_bound_checks": mixed_checks,
        "mixed_support_equality_pattern_checks": mixed_checks,
        "mixed_support_bound_attaining_count": mixed_equalities,
        "low_cap_homogeneity_checks": support_count,
        "cardinality_layer_sizes": layer_sizes, "full_support_cost": costs[-1],
        "first_strict_example": first_strict, "all_checks_passed": True,
    }


def partitions(label_count):
    """Canonical restricted-growth enumeration; each partition appears once."""
    blocks = [1]

    def extend(label):
        if label == label_count:
            yield tuple(blocks)
            return
        bit = 1 << label
        for i in range(len(blocks)):
            blocks[i] |= bit
            yield from extend(label+1)
            blocks[i] ^= bit
        blocks.append(bit)
        yield from extend(label+1)
        blocks.pop()

    yield from extend(1)


def validate_partition_masks(label_count, blocks):
    seen = 0
    universe = (1 << label_count)-1
    require(bool(blocks), "Partition must have at least one piece")
    minima = []
    for block in blocks:
        require(0 < block <= universe, "Empty or out-of-range partition piece")
        require((seen & block) == 0, "Partition pieces overlap")
        seen |= block
        minima.append((block & -block).bit_length()-1)
    require(seen == universe, "Partition does not cover all labels")
    require(minima == sorted(minima), "Partition block order is not canonical")


def stirling_row(n):
    counts = [1]
    for size in range(1, n+1):
        counts = [0]+[(m*counts[m] if m < len(counts) else 0)+counts[m-1]
                      for m in range(1, size+1)]
    return counts


def witness_record(t, blocks, cached_costs):
    label_count = 1 << t
    validate_partition_masks(label_count, blocks)
    labels = [list(indices(block)) for block in blocks]
    flattened = [label for piece in labels for label in piece]
    require(all(labels), "Independent witness check found an empty piece")
    require(sorted(flattened) == list(range(label_count)),
            "Independent witness coverage/disjointness check failed")
    recomputed = [dimension_cost_double_sum(t, piece) for piece in labels]
    require([cached_costs[block] for block in blocks] == recomputed,
            "Independent witness cost mismatch")
    return {"pieces": labels,
            "piece_label_cardinalities": [[label.bit_count() for label in piece] for piece in labels],
            "piece_costs": recomputed, "maximum_cost": max(recomputed),
            "independent_double_sum_recomputation_passed": True,
            "coverage_nonempty_disjoint_checks_passed": True}


def gaps(t, m, maximum_cost):
    rational_bound = Fraction(1792**t, m*m)
    integer_bound = 448**t * (((1 << t)+m-1)//m)**2
    require(maximum_cost >= rational_bound and maximum_cost >= integer_bound,
            f"Partition lower-bound failure at t={t}, m={m}")
    return {"rational_cover_lower_bound": fraction(rational_bound),
            "additive_gap_from_rational_bound": fraction(maximum_cost-rational_bound),
            "ratio_to_rational_bound": fraction(Fraction(maximum_cost)/rational_bound),
            "rational_bound_attained": maximum_cost == rational_bound,
            "integer_cardinality_lower_bound": integer_bound,
            "additive_gap_from_integer_bound": maximum_cost-integer_bound}


def optimize_partitions(t, costs):
    label_count = 1 << t
    expected_counts = stirling_row(label_count)
    seen = set()
    by_m = {}
    for blocks in partitions(label_count):
        validate_partition_masks(label_count, blocks)
        require(blocks not in seen, "Duplicate set partition")
        seen.add(blocks)
        m = len(blocks)
        maximum = max(costs[block] for block in blocks)
        key = tuple(tuple(indices(block)) for block in blocks)
        state = by_m.setdefault(m, {"enumerated": 0, "minimum": None, "ties": 0,
                                   "witness": None, "key": None})
        state["enumerated"] += 1
        if state["minimum"] is None or maximum < state["minimum"]:
            state.update(minimum=maximum, ties=1, witness=blocks, key=key)
        elif maximum == state["minimum"]:
            state["ties"] += 1
            if key < state["key"]:
                state.update(witness=blocks, key=key)
    require(len(seen) == KNOWN_BELL[label_count] == sum(expected_counts),
            f"Bell count mismatch for {label_count} labels")
    frontier, at_most = [], []
    prefix_minimum = prefix_witness_m = None
    prefix_ties = cumulative_count = 0
    for m in range(1, label_count+1):
        state = by_m[m]
        require(state["enumerated"] == expected_counts[m],
                f"Stirling count mismatch at t={t}, m={m}")
        witness = witness_record(t, state["witness"], costs)
        require(witness["maximum_cost"] == state["minimum"], "Winner recomputation failed")
        frontier.append({"m": m, "partitions_enumerated": state["enumerated"],
                         "optimal_maximum_cost": state["minimum"],
                         "optimal_partition_count": state["ties"],
                         **gaps(t, m, state["minimum"]), "witness": witness})
        cumulative_count += state["enumerated"]
        if prefix_minimum is None or state["minimum"] < prefix_minimum:
            prefix_minimum, prefix_witness_m, prefix_ties = state["minimum"], m, state["ties"]
        elif state["minimum"] == prefix_minimum:
            prefix_ties += state["ties"]
        prefix_witness = witness_record(t, by_m[prefix_witness_m]["witness"], costs)
        require(prefix_witness["maximum_cost"] == prefix_minimum, "Prefix winner recomputation failed")
        at_most.append({"m": m, "partitions_considered": cumulative_count,
                        "optimal_maximum_cost": prefix_minimum,
                        "optimal_partition_count": prefix_ties,
                        "witness_piece_count": prefix_witness_m,
                        **gaps(t, m, prefix_minimum), "witness": prefix_witness})
    return {"t": t, "label_count": label_count, "partitions_enumerated": len(seen),
            "coverage_nonempty_disjoint_checks": len(seen),
            "enumeration_count_checked_against_bell_and_stirling": True,
            "optimality_domain": "set partitions into nonempty pieces",
            "witness_tie_break": "lexicographically smallest tuple of sorted pieces; pieces ordered by minimum label",
            "at_most_tie_break": "fewest pieces, then the exact-piece-count witness tie break",
            "frontier_exactly_m": frontier, "frontier_at_most_m": at_most}


def constructions(t, costs):
    label_count = 1 << t
    layers = tuple(sum(1 << label for label in range(label_count)
                       if label.bit_count() == weight) for weight in range(t+1))
    singletons = tuple(1 << label for label in range(label_count))
    full = ((1 << label_count)-1,)
    output = []
    for name, blocks in [("full_support", full), ("cardinality_layers", layers),
                         ("singletons", singletons)]:
        witness = witness_record(t, blocks, costs)
        if name != "full_support":
            require(all(costs[block] == 448**t * block.bit_count()**2 for block in blocks),
                    f"Homogeneous construction equality failed: {name}, t={t}")
        if name == "singletons":
            require(witness["maximum_cost"] == 448**t, "Singleton cost mismatch")
        output.append({"construction": name, "m": len(blocks),
                       **gaps(t, len(blocks), witness["maximum_cost"]), "witness": witness})
    return {"t": t, "label_count": label_count, "constructions": output}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("results.json"))
    args = parser.parse_args()
    source = Path(__file__).resolve()
    initial_source_hash = sha256(source)
    lean_reference = source.parents[2] / "Research/ContractionCover.lean"
    reference_hash = sha256(lean_reference)
    started = datetime.now(timezone.utc).isoformat()
    started_ns = perf_counter_ns()
    timings = []
    supports, optima, construction_results = [], [], []
    for t in range(SUPPORT_T_MAX+1):
        stage = perf_counter_ns()
        costs, support_report = check_all_supports(t)
        timings.append({"stage": "all_supports", "t": t, "elapsed_ns": perf_counter_ns()-stage})
        supports.append(support_report)
        if t <= PARTITION_T_MAX:
            stage = perf_counter_ns()
            optima.append(optimize_partitions(t, costs))
            timings.append({"stage": "all_set_partitions", "t": t, "elapsed_ns": perf_counter_ns()-stage})
        construction_results.append(constructions(t, costs))
    total_supports = sum(row["supports_checked"] for row in supports)
    total_partitions = sum(row["partitions_enumerated"] for row in optima)
    require(total_supports == 65814, "Unexpected total support count")
    require(total_partitions == 4158, "Unexpected total partition count")
    require(sha256(source) == initial_source_hash, "Executable source changed during run")
    require(sha256(lean_reference) == reference_hash, "Referenced Lean source changed during run")
    mathematical_results = {
        "support_checks": supports, "set_partition_optima": optima,
        "explicit_constructions": construction_results,
        "totals": {"supports_checked": total_supports, "set_partitions_checked": total_partitions,
                   "exact_m_frontier_entries": sum(len(row["frontier_exactly_m"]) for row in optima),
                   "at_most_m_frontier_entries": sum(len(row["frontier_at_most_m"]) for row in optima),
                   "equality_supports_including_empty": sum(row["equality_support_count_including_empty"] for row in supports),
                   "mixed_support_bound_checks": sum(row["mixed_support_quantitative_bound_checks"] for row in supports),
                   "mixed_support_bound_attaining_count": sum(row["mixed_support_bound_attaining_count"] for row in supports),
                   "unordered_pair_terms_evaluated": sum(row["unordered_pair_terms_evaluated"] for row in supports)},
    }
    canonical = json.dumps(mathematical_results, sort_keys=True, separators=(",", ":")).encode()
    elapsed = perf_counter_ns()-started_ns
    receipt = {
        "schema": "contraction-boundary-exhaustive-v1", "public_byline": "Dom the Developer",
        "success": True, "status": "all_bounded_exact_checks_passed", "started_utc": started,
        "source": {"path": str(source), "sha256": initial_source_hash},
        "lean_formula_reference": {"path": str(lean_reference), "sha256": reference_hash,
                                   "scope": "Reference only; this experiment does not invoke Lean."},
        "python": {"version": sys.version, "implementation": platform.python_implementation(),
                   "platform": platform.platform(), "external_dependencies": []},
        "bounds": {"support_t_min": 0, "support_t_max": SUPPORT_T_MAX,
                   "partition_t_min": 0, "partition_t_max": PARTITION_T_MAX,
                   "maximum_supports_at_one_t": 65536, "maximum_partitions_at_one_t": 4140},
        "formulas": {
            "dimension_product": "P_t(S) = (sum over Q in S of 8^t*7^|Q|) * (sum over Q in S of 8^t*7^(t-|Q|))",
            "local_bound": "448^t * |S|^2 <= P_t(S)",
            "pairwise_slack": "P_t(S)-448^t*|S|^2 = sum over unordered pairs {Q,R} in S of 64^t*7^(t-d)*(7^d-1)^2, d=abs(|Q|-|R|)",
            "equality": "Local equality iff all labels in S have the same cardinality; empty support satisfies this vacuously.",
            "mixed_support_bound": "For nonhomogeneous S, 7*(P_t(S)-448^t*|S|^2) >= 36*448^t*(|S|-1).",
            "mixed_support_equality": "Equality in the mixed bound iff exactly two adjacent cardinalities occur and one of their multiplicities is one.",
            "low_cap_homogeneity": "7*P_t(S) < 64*448^t implies all labels in S have the same cardinality.",
            "rational_cover_bound": "1792^t / m^2",
        },
        "scope": ["All mathematical calculations and certificates use integers and reduced rational fractions.",
                  "Set-partition optimality is exhaustive only for the listed finite t and m.",
                  "At-most-m optima are prefix minima of the exact-piece-count optima.",
                  "Arbitrary overlapping-cover optimality requires a separate disjointization proof.",
                  "No factoring algorithm, cryptographic target, or recovery experiment is run."],
        "mathematical_results_sha256": hashlib.sha256(canonical).hexdigest(),
        "mathematical_results": mathematical_results,
        "timings": {"total_elapsed_ns": elapsed,
                    "total_elapsed_seconds_decimal": f"{elapsed//10**9}.{elapsed%10**9:09d}",
                    "stages": timings},
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    temporary = args.output.with_suffix(args.output.suffix+".tmp")
    temporary.write_text(json.dumps(receipt, indent=2)+"\n")
    temporary.replace(args.output)
    print(f"PASS: {total_supports} supports; {total_partitions} set partitions; all exact checks passed.")
    print(f"Mathematical results SHA256: {receipt['mathematical_results_sha256']}")
    print(f"Elapsed seconds: {receipt['timings']['total_elapsed_seconds_decimal']}")
    print(f"Results: {args.output.resolve()}")


if __name__ == "__main__":
    main()
