#!/usr/bin/env python3
"""Audit the fixed completed 20-bit experiment without running its programs.

Only frozen artifacts and source text are read. Neither generator nor worker is
imported or executed. Expected records use independent bounded arithmetic and a
complete small square set. No tuning/target interface or recovery extension is
provided. Only verification.json is written. Checks do not use Python assert.
"""
import ast
from bisect import bisect_right
from collections import Counter
import hashlib
import json
from pathlib import Path
import platform
import random
import sys

HERE = Path(__file__).resolve().parent
CONFIG = {"max_bits": 20, "position_budget": 2048, "filter_moduli": [3, 5, 7, 11, 13]}
COHORTS = {"balanced_nonclose": 40, "close_controls": 20, "unbalanced": 40}
METHODS = ("trial_reference", "plain_discriminant", "filtered_discriminant")
PHASES = ("setup", "online", "verify")
SEED = 2026120207
REPETITIONS = 7
ARTIFACTS = ("inputs.json", "ground_truth.json", "protocol.json", "results.json", "summary.json")
SOURCES = ("run_experiment.py", "toy_count_worker.py", "verify_results.py")
SCALAR_EVENTS = ("positions", "discriminant_constructions", "exact_isqrt_calls",
                 "square_comparisons", "modular_reductions", "table_lookups",
                 "trial_remainders", "decode_attempts")
ARRAY_EVENTS = ("stage_calls", "stage_passes")
MAX_S = 2 * 1024 + 2 * (CONFIG["position_budget"] - 1)
SQUARES = tuple(root * root for root in range(MAX_S + 1))
SQUARE_ROOTS = dict(zip(SQUARES, range(MAX_S + 1)))
SQUARE_RESIDUES = tuple({root * root % m for root in range(m)} for m in CONFIG["filter_moduli"])


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical_digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


class Audit:
    """Record all encountered mismatches with checks unaffected by python -O."""

    def __init__(self):
        self.assertions = 0
        self.failures = []
        self.details = {}

    def check(self, condition, path, message, observed=None, expected=None):
        self.assertions += 1
        if not condition:
            self.failures.append({"path": path, "message": message,
                                  "observed": observed, "expected": expected})
        return condition

    def equal(self, observed, expected, path):
        if type(observed) is not type(expected):
            self.check(False, path, "Type mismatch", type(observed).__name__, type(expected).__name__)
        elif isinstance(expected, dict):
            self.check(set(observed) == set(expected), path, "Dictionary keys differ",
                       sorted(observed), sorted(expected))
            for key in expected:
                if key in observed:
                    self.equal(observed[key], expected[key], f"{path}.{key}")
        elif isinstance(expected, list):
            self.check(len(observed) == len(expected), path, "List lengths differ", len(observed), len(expected))
            for index, (actual, wanted) in enumerate(zip(observed, expected)):
                self.equal(actual, wanted, f"{path}[{index}]")
        else:
            self.check(observed == expected, path, "Values differ", observed, expected)

    def keys(self, value, names, path):
        self.check(isinstance(value, dict) and set(value) == set(names), path, "Unexpected schema fields",
                   sorted(value) if isinstance(value, dict) else type(value).__name__, sorted(names))

    def natural(self, value, path):
        self.check(type(value) is int and value >= 0, path, "Expected a nonnegative integer", value)


def source_constant(text, name):
    """Inspect literal assignments through AST; never execute source."""
    found = [ast.literal_eval(node.value) for node in ast.parse(text).body
             if isinstance(node, ast.Assign) and any(isinstance(target, ast.Name) and target.id == name
                                                      for target in node.targets)]
    if len(found) != 1:
        raise ValueError(f"Expected one literal assignment to {name}")
    return found[0]


def floor_root(number):
    return bisect_right(SQUARES, number) - 1


def blank_events():
    return {**dict.fromkeys(SCALAR_EVENTS, 0), "stage_calls": [0] * 5, "stage_passes": [0] * 5}


def add_events(records):
    total = blank_events()
    for record in records:
        for key in SCALAR_EVENTS:
            total[key] += record["counts"][key]
        for key in ARRAY_EVENTS:
            total[key] = [x + y for x, y in zip(total[key], record["counts"][key])]
    return total


def verify_fixture(audit, docs, raw):
    inputs, labels, protocol = (docs[name] for name in ARTIFACTS[:3])
    audit.keys(inputs, ("schema_version", "configuration", "cases"), "inputs")
    audit.keys(labels, ("schema_version", "seed", "cases", "generation"), "labels")
    for name in ARTIFACTS:
        audit.equal(docs[name]["schema_version"], 1, f"{name}.schema_version")
    audit.equal(inputs["configuration"], CONFIG, "inputs.configuration")
    audit.equal(labels["seed"], SEED, "labels.seed")
    for source, constant, expected in (("run_experiment.py", "CONFIG", CONFIG),
                                       ("run_experiment.py", "SEED", SEED),
                                       ("toy_count_worker.py", "CONFIG", CONFIG),
                                       ("toy_count_worker.py", "REPETITIONS", REPETITIONS)):
        audit.equal(source_constant(raw[source].decode(), constant), expected, f"{source}.{constant}")
    audit.equal(protocol, {
        "schema_version": 1, "public_input_sha256": sha256(raw["inputs.json"]),
        "worker_sha256": sha256(raw["toy_count_worker.py"]), "configuration": CONFIG,
        "cohort_sizes": COHORTS, "repetitions": REPETITIONS, "max_cases": 100,
        "worker_access": "Copied script, isolated cwd, stdin public JSON; no label path passed",
        "scope": "Fixed 20-bit noncryptographic experiment; no performance extrapolation"}, "protocol")
    cases, label_rows = inputs["cases"], labels["cases"]
    safe = audit.check(type(cases) is list and len(cases) == 100, "inputs.cases", "Exactly 100 public cases required")
    safe &= audit.check(type(label_rows) is list and len(label_rows) == 100, "labels.cases", "Exactly 100 labels required")
    if not safe:
        raise ValueError("Refusing arithmetic outside the fixed fixture size")
    for index, case in enumerate(cases):
        audit.keys(case, ("case_id", "N"), f"inputs.cases[{index}]")
        audit.equal(case["case_id"], f"case-{index + 1:03d}", f"inputs.cases[{index}].case_id")
        safe &= audit.check(type(case["N"]) is int and (1 << 19) <= case["N"] < (1 << 20)
                            and case["N"] % 2 == 1, f"inputs.cases[{index}].N",
                            "Odd exact-20-bit N required", case["N"])
    for index, label in enumerate(label_rows):
        audit.keys(label, ("case_id", "N", "cohort", "p", "q"), f"labels.cases[{index}]")
        safe &= audit.check(type(label["p"]) is int and type(label["q"]) is int
                            and 2 <= label["p"] < label["q"] < 8192,
                            f"labels.cases[{index}]", "Bounded distinct ordered labels required")
    if not safe:
        raise ValueError("Refusing arithmetic outside the supplied small bounds")
    audit.equal(len({case["N"] for case in cases}), 100, "inputs.distinct_products")
    audit.equal([row["case_id"] for row in label_rows], [case["case_id"] for case in cases], "labels.ordered_ids")
    audit.equal(dict(Counter(row["cohort"] for row in label_rows)), COHORTS, "labels.cohort_counts")

    # Exhaust all possible small divisors, independently of the generator's
    # early-exit primality helper; then derive that helper's recorded work.
    prime_lists, primality_calls, trial_remainders = [], 0, 0
    for lower, upper in ((64, 128), (512, 1024), (4096, 8192)):
        primes = []
        for number in range(lower, upper):
            root = floor_root(number)
            divisors = [d for d in range(2, root + 1) if number % d == 0]
            primality_calls += 1
            trial_remainders += (divisors[0] if divisors else root) - 1
            if not divisors:
                primes.append(number)
        prime_lists.append(primes)
    small, medium, big = prime_lists
    all_primes = set(small + medium + big)
    close = [p for p in medium if p >= 725]
    pairs = {
        "balanced_nonclose": [(p, q) for p in medium for q in medium if p < q and q - p > 16],
        "close_controls": [(close[i], close[i + 1]) for i in range(len(close) - 1)
                           if close[i + 1] - close[i] <= 16],
        "unbalanced": [(p, q) for p in small for q in big]}
    eligible = {cohort: [(p, q) for p, q in pool if (1 << 19) <= p * q < (1 << 20)]
                for cohort, pool in pairs.items()}
    eligible_sets = {cohort: set(pool) for cohort, pool in eligible.items()}
    for case, label in zip(cases, label_rows):
        prefix = f"labels.{case['case_id']}"
        audit.equal(label["N"], case["N"], f"{prefix}.N")
        audit.equal(label["p"] * label["q"], case["N"], f"{prefix}.product")
        audit.check(label["p"] in all_primes and label["q"] in all_primes,
                    f"{prefix}.primality", "Both labels must independently be prime")
        audit.check((label["p"], label["q"]) in eligible_sets.get(label["cohort"], set()),
                    f"{prefix}.eligibility", "Complete cohort definition must hold")
    generation = {"primality_calls": primality_calls, "trial_remainders": trial_remainders,
                  "pool_receipts": {cohort: {"pre_bit_filter_pairs": len(pairs[cohort]),
                                             "eligible_pairs": len(eligible[cohort]), "selected": count}
                                    for cohort, count in COHORTS.items()}}
    audit.keys(labels["generation"], (*generation, "elapsed_ns"), "generation")
    audit.equal({key: labels["generation"][key] for key in generation}, generation, "generation.event_ledger")
    audit.natural(labels["generation"]["elapsed_ns"], "generation.elapsed_ns")

    # Reuse the documented standard PRNG, but not any experiment helper.
    state, regenerated = random.Random(SEED), []
    for cohort, count in COHORTS.items():
        regenerated.extend({"cohort": cohort, "p": p, "q": q, "N": p * q}
                           for p, q in state.sample(eligible[cohort], count))
    state.shuffle(regenerated)
    regenerated_labels = [{"case_id": f"case-{i + 1:03d}", **row} for i, row in enumerate(regenerated)]
    regenerated_inputs = {"schema_version": 1, "configuration": CONFIG,
                          "cases": [{"case_id": row["case_id"], "N": row["N"]} for row in regenerated_labels]}
    audit.equal(label_rows, regenerated_labels, "fixture_regeneration.labels")
    audit.equal(inputs, regenerated_inputs, "fixture_regeneration.public_inputs")
    serialized = (json.dumps(regenerated_inputs, indent=2, sort_keys=True) + "\n").encode()
    audit.equal(sha256(raw["inputs.json"]), sha256(serialized), "fixture_regeneration.public_bytes_sha256")
    audit.details["fixture_regeneration"] = {
        "cases": 100, "seed": SEED, "cohort_sizes": COHORTS,
        "independently_reconstructed_generation": generation,
        "regenerated_public_input_sha256": sha256(serialized),
        "sampler": "Standard Python Random; neither experiment source imported or executed",
        "excluded_observation": "Generation elapsed time is not regenerated"}
    return cases, {row["case_id"]: row for row in label_rows}


def expected_case(case):
    """Reconstruct the complete finite window using public N only."""
    number = case["N"]
    root = floor_root(number)
    start = 2 * (root + int(root * root < number))
    window = []
    for index in range(CONFIG["position_budget"]):
        coordinate = start + 2 * index
        discriminant = coordinate * coordinate - 4 * number
        gap = SQUARE_ROOTS.get(discriminant)
        flags = tuple(discriminant % modulus in residues
                      for modulus, residues in zip(CONFIG["filter_moduli"], SQUARE_RESIDUES))
        decoded, checked = None, False
        if gap is not None and (coordinate - gap) % 2 == 0:
            left, right = (coordinate - gap) // 2, (coordinate + gap) // 2
            checked = True
            if 1 < left <= right < number and left * right == number:
                decoded = [left, right]
        window.append({"s": coordinate, "D": discriminant, "square": gap is not None,
                       "flags": flags, "checked": checked, "answer": decoded})
    first_answer = next((i for i, row in enumerate(window) if row["answer"] is not None), None)
    visited = CONFIG["position_budget"] if first_answer is None else first_answer + 1
    answer = None if first_answer is None else window[first_answer]["answer"]
    expected = {}
    for method in ("plain_discriminant", "filtered_discriminant"):
        prefix, counts = window[:visited], blank_events()
        counts["positions"] = counts["discriminant_constructions"] = visited
        if method == "filtered_discriminant":
            # Count each stage by set predicates on the prefix, independently of
            # the worker's loop-and-break implementation.
            counts["stage_calls"] = [sum(all(row["flags"][:stage]) for row in prefix) for stage in range(5)]
            counts["stage_passes"] = [sum(all(row["flags"][:stage + 1]) for row in prefix) for stage in range(5)]
            counts["modular_reductions"] = counts["table_lookups"] = sum(counts["stage_calls"])
            checked_rows = [row for row in prefix if all(row["flags"])]
        else:
            checked_rows = prefix
        counts["exact_isqrt_calls"] = counts["square_comparisons"] = len(checked_rows)
        counts["decode_attempts"] = sum(row["square"] for row in checked_rows)
        verified = sum(row["checked"] for row in checked_rows)
        expected[method] = {
            "case_id": case["case_id"], "N": number, "method": method,
            "status": "budget_exhausted" if answer is None else "verified_answer",
            "answer": answer, "start_s": start, "last_s": window[visited - 1]["s"],
            "setup": {"isqrt_calls": 1}, "counts": counts,
            "verification": {"candidate_checks": verified, "multiplications": verified}}
    # Full small odd-divisor enumeration is audit work, not a method fallback.
    divisors = list(range(3, root + 1, 2))
    hits = [(i, divisor) for i, divisor in enumerate(divisors) if number % divisor == 0]
    first_hit = hits[0] if hits else None
    trial_answer = None if first_hit is None else [first_hit[1], number // first_hit[1]]
    counts = blank_events()
    counts["trial_remainders"] = len(divisors) if first_hit is None else first_hit[0] + 1
    counts["decode_attempts"] = int(first_hit is not None)
    expected["trial_reference"] = {
        "case_id": case["case_id"], "N": number, "method": "trial_reference",
        "status": "reference_exhausted" if trial_answer is None else "verified_answer",
        "answer": trial_answer, "start_s": start, "last_s": None,
        "setup": {"isqrt_calls": 1}, "counts": counts,
        "verification": {"candidate_checks": int(first_hit is not None),
                         "multiplications": int(first_hit is not None)}}
    return expected, window, first_answer


def verify_records(audit, docs, raw, cases, truth):
    results = docs["results.json"]
    audit.keys(results, ("schema_version", "public_input_sha256", "public_keys", "configuration",
                         "deterministic_result_sha256", "repetitions", "construction", "records",
                         "timing_trials", "environment", "notes"), "results")
    audit.equal(results["configuration"], CONFIG, "results.configuration")
    audit.equal(results["public_input_sha256"], sha256(raw["inputs.json"]), "results.public_input_sha256")
    audit.equal(results["public_keys"], ["cases", "configuration", "schema_version"], "results.public_keys")
    audit.equal(results["repetitions"], REPETITIONS, "results.repetitions")
    records = results["records"]
    if not audit.check(type(records) is list and len(records) == 300, "results.records", "Exactly 300 retained records required"):
        raise ValueError("Unexpected retained-record count")
    expected_records, coverage = [], []
    full_window = {"cases": 100, "positions_per_case": 2048, "positions": 0,
                   "exact_square_membership_checks": 0, "residue_membership_checks": 0,
                   "square_implies_each_filter_checks": 0, "exact_square_positions": 0,
                   "nontrivial_answer_positions": 0, "all_filters_pass_positions": 0,
                   "stage_individual_acceptances": [0] * 5,
                   "false_rejections": 0, "invalid_decodes": 0}
    for case in cases:
        expected, window, first_answer = expected_case(case)
        expected_records.extend(expected.values())
        number, root = case["N"], floor_root(case["N"])
        audit.check(root * root <= number < (root + 1) * (root + 1),
                    f"reference.{case['case_id']}.floor_root", "Independent root bracket")
        for index, row in enumerate(window):
            full_window["positions"] += 1
            full_window["exact_square_membership_checks"] += 1
            full_window["residue_membership_checks"] += 5
            full_window["square_implies_each_filter_checks"] += 5
            full_window["exact_square_positions"] += row["square"]
            full_window["nontrivial_answer_positions"] += row["answer"] is not None
            full_window["all_filters_pass_positions"] += all(row["flags"])
            audit.check(0 <= row["D"] <= MAX_S * MAX_S, f"window.{case['case_id']}[{index}].D",
                        "Complete independent square-set coverage")
            for stage, keep in enumerate(row["flags"]):
                full_window["stage_individual_acceptances"][stage] += keep
                rejected_square = row["square"] and not keep
                full_window["false_rejections"] += rejected_square
                audit.check(not rejected_square, f"window.{case['case_id']}[{index}].filter[{stage}]",
                            "Every exact integer square must pass every modular filter")
            invalid_decode = row["square"] and row["answer"] is None
            full_window["invalid_decodes"] += invalid_decode
            audit.check(not invalid_decode, f"window.{case['case_id']}[{index}].decode",
                        "Every square in this supplied odd-semiprime window decodes nontrivially")
        # Join withheld labels only after the N-only reference has determined
        # the answer and first position; this is never evaluator input.
        label = truth[case["case_id"]]
        target_s = label["p"] + label["q"]
        offset = target_s - expected["plain_discriminant"]["start_s"]
        audit.check(offset >= 0 and offset % 2 == 0, f"coverage.{case['case_id']}.coordinate",
                    "Expected even nonnegative target offset")
        target_index, covered = offset // 2, offset // 2 < CONFIG["position_budget"]
        audit.equal(first_answer, target_index if covered else None, f"coverage.{case['case_id']}.first_answer")
        for method in METHODS:
            if expected[method]["answer"] is not None:
                audit.equal(expected[method]["answer"], [label["p"], label["q"]],
                            f"reference.{case['case_id']}.{method}.label_agreement")
        coverage.append({"case_id": case["case_id"], "N": number, "cohort": label["cohort"],
                         "label_derived_target_s": target_s,
                         "label_derived_target_position_zero_based": target_index,
                         "positions_needed_in_declared_scan": target_index + 1,
                         "target_inside_budget": covered,
                         "independent_first_answer_position_zero_based": first_answer})
    expected_records.sort(key=lambda row: (row["method"], row["case_id"]))
    pure_records = [{key: value for key, value in row.items() if key != "timing_ns"} for row in records]
    audit.equal(pure_records, expected_records, "results.records_without_timing")
    audit.equal(canonical_digest(pure_records), results["deterministic_result_sha256"], "results.record_digest")
    audit.equal(canonical_digest(expected_records), results["deterministic_result_sha256"], "results.independent_digest")
    indexed = {(row["method"], row["case_id"]): row for row in records}
    audit.equal(len(indexed), 300, "results.unique_method_case_pairs")
    for case in cases:
        plain, filtered = (indexed[method, case["case_id"]] for method in ("plain_discriminant", "filtered_discriminant"))
        for field in ("answer", "status", "start_s", "last_s"):
            audit.equal(filtered[field], plain[field], f"method_agreement.{case['case_id']}.{field}")
        audit.equal(filtered["counts"]["positions"], plain["counts"]["positions"],
                    f"method_agreement.{case['case_id']}.positions")
        count = filtered["counts"]
        audit.equal(count["modular_reductions"], sum(count["stage_calls"]), f"filter_ledger.{case['case_id']}.reductions")
        audit.equal(count["table_lookups"], sum(count["stage_calls"]), f"filter_ledger.{case['case_id']}.lookups")
        audit.equal(count["exact_isqrt_calls"], count["stage_passes"][-1], f"filter_ledger.{case['case_id']}.exact_checks")
    audit.equal(full_window["positions"], 204800, "full_window.total_positions")
    audit.details["full_window_soundness"] = full_window
    cohort_coverage = {}
    for cohort in COHORTS:
        rows = [row for row in coverage if row["cohort"] == cohort]
        positions = [row["label_derived_target_position_zero_based"] for row in rows]
        cohort_coverage[cohort] = {"cases": len(rows), "inside_budget": sum(row["target_inside_budget"] for row in rows),
                                   "outside_budget": sum(not row["target_inside_budget"] for row in rows),
                                   "target_position_min_zero_based": min(positions),
                                   "target_position_max_zero_based": max(positions)}
    audit.details["coverage_from_withheld_labels"] = {
        "meaning": "Audit-only target diagnostics, not evaluator inputs or a fallback",
        "per_cohort": cohort_coverage, "cases": coverage}
    audit.details["retained_method_records_rederived"] = 300
    return expected_records, indexed


def verify_construction_and_timing(audit, docs, raw, expected_records, indexed, truth):
    results, summary = docs["results.json"], docs["summary.json"]
    construction = results["construction"]
    audit.keys(construction, ("elapsed_ns", "table_cells", "enumeration_modular_reductions",
                              "table_writes", "table_shallow_container_bytes"), "construction")
    construction_events = {"table_cells": 39, "enumeration_modular_reductions": 39, "table_writes": 39}
    for field, value in construction_events.items():
        audit.equal(construction[field], value, f"construction.{field}")
    audit.natural(construction["elapsed_ns"], "construction.elapsed_ns")
    audit.natural(construction["table_shallow_container_bytes"], "construction.shallow_bytes")
    environment = results["environment"]
    audit.keys(environment, ("python", "platform", "peak_rss_kib_before_serialization"), "environment")
    audit.natural(environment["peak_rss_kib_before_serialization"], "environment.peak_rss")
    same_runtime = environment["python"] == sys.version and environment["platform"] == platform.platform()
    tables = tuple(tuple(value in residues for value in range(modulus))
                   for modulus, residues in zip(CONFIG["filter_moduli"], SQUARE_RESIDUES))
    shallow_bytes = sys.getsizeof(tables) + sum(sys.getsizeof(table) for table in tables)
    if same_runtime:
        audit.equal(construction["table_shallow_container_bytes"], shallow_bytes,
                    "construction.independent_shallow_container_bytes")
    audit.details["construction"] = {
        **construction_events, "square_residue_set_sizes": [len(residues) for residues in SQUARE_RESIDUES],
        "table_writes_scope": "39 enumeration assignments after initialization; excludes 39 initial False cells",
        "runtime_matches_worker": same_runtime,
        "shallow_container_bytes_reconstructed": shallow_bytes if same_runtime else None,
        "memory_scope": "Tuple containers only; RSS is an unverified process-wide observation"}

    trials = results["timing_trials"]
    if not audit.check(type(trials) is list and len(trials) == REPETITIONS, "timing_trials", "Seven repetitions required"):
        raise ValueError("Unexpected timing-trial count")
    for record in results["records"]:
        path = f"record_timing.{record['method']}.{record['case_id']}"
        audit.keys(record["timing_ns"], PHASES, path)
        for phase in PHASES:
            audit.natural(record["timing_ns"][phase], f"{path}.{phase}")
    for index, trial in enumerate(trials):
        path = f"timing_trials[{index}]"
        audit.keys(trial, ("build_ns", "harness_elapsed_ns", "methods", "first_input"), path)
        for field in ("build_ns", "harness_elapsed_ns"):
            audit.natural(trial[field], f"{path}.{field}")
        audit.keys(trial["methods"], METHODS, f"{path}.methods")
        audit.keys(trial["first_input"], METHODS, f"{path}.first_input")
        for method in METHODS:
            for section in ("methods", "first_input"):
                audit.keys(trial[section][method], PHASES, f"{path}.{section}.{method}")
                for phase in PHASES:
                    audit.natural(trial[section][method][phase], f"{path}.{section}.{method}.{phase}")
            for phase in PHASES:
                audit.check(trial["first_input"][method][phase] <= trial["methods"][method][phase],
                            f"{path}.{method}.{phase}", "First-input phase cannot exceed batch phase")
        attributed = trial["build_ns"] + sum(sum(trial["methods"][method].values()) for method in METHODS)
        audit.check(attributed <= trial["harness_elapsed_ns"], f"{path}.contained_durations",
                    "Attributed durations must fit inside the harness observation", attributed, trial["harness_elapsed_ns"])
    audit.equal(trials[0]["build_ns"], construction["elapsed_ns"], "timing.first_build")
    for method in METHODS:
        audit.equal(trials[0]["methods"][method],
                    {phase: sum(indexed[method, f"case-{i:03d}"]["timing_ns"][phase] for i in range(1, 101))
                     for phase in PHASES}, f"timing.first_trial_record_totals.{method}")
        audit.equal(trials[0]["first_input"][method], indexed[method, "case-001"]["timing_ns"],
                    f"timing.first_trial_first_input.{method}")

    expected_summary = {}
    for method in METHODS:
        expected_summary[method] = {}
        for cohort in COHORTS:
            rows = [row for row in expected_records if row["method"] == method and truth[row["case_id"]]["cohort"] == cohort]
            events = add_events(rows)
            expected_summary[method][cohort] = {
                "cases": len(rows), "verified": sum(row["answer"] is not None for row in rows),
                "budget_exhausted": sum(row["status"] == "budget_exhausted" for row in rows),
                **{key: events[key] for key in ("positions", "exact_isqrt_calls", "modular_reductions",
                                               "trial_remainders", "stage_calls", "stage_passes")}}
    audit.equal(summary["summary"], expected_summary, "summary.per_cohort")
    expected_timing = {}
    for method in METHODS:
        batch = [sum(trial["methods"][method][phase] for phase in PHASES)
                 + (trial["build_ns"] if method == "filtered_discriminant" else 0) for trial in trials]
        first = [sum(trial["first_input"][method][phase] for phase in PHASES)
                 + (trial["build_ns"] if method == "filtered_discriminant" else 0) for trial in trials]
        expected_timing[method] = {
            "phase_medians_ns": {phase: sorted(trial["methods"][method][phase] for trial in trials)[3] for phase in PHASES},
            "cold_batch_median_ns": sorted(batch)[3], "cold_batch_min_ns": min(batch), "cold_batch_max_ns": max(batch),
            "cold_first_input_median_ns": sorted(first)[3], "amortized_per_input_ns": sorted(batch)[3] / 100}
    audit.equal(summary["timing"], expected_timing, "summary.timing_arithmetic")
    audit.keys(summary, ("schema_version", "results_sha256", "public_input_sha256", "summary", "timing",
                         "recovery_output_checks", "parent_audit_ns", "worker_process_elapsed_ns",
                         "raw_results_frozen_before_label_join", "first_input_case_id",
                         "first_input_cohort", "first_input_solved"), "summary")
    audit.equal(summary["results_sha256"], sha256(raw["results.json"]), "summary.results_sha256")
    audit.equal(summary["public_input_sha256"], sha256(raw["inputs.json"]), "summary.public_input_sha256")
    audit.equal(summary["recovery_output_checks"], sum(row["answer"] is not None for row in expected_records),
                "summary.recovery_output_checks")
    audit.equal(summary["raw_results_frozen_before_label_join"], True, "summary.label_join_claim")
    audit.equal(summary["first_input_case_id"], "case-001", "summary.first_input_case_id")
    audit.equal(summary["first_input_cohort"], truth["case-001"]["cohort"], "summary.first_input_cohort")
    audit.equal(summary["first_input_solved"], {method: indexed[method, "case-001"]["answer"] is not None for method in METHODS},
                "summary.first_input_solved")
    for field in ("parent_audit_ns", "worker_process_elapsed_ns"):
        audit.natural(summary[field], f"summary.{field}")
    audit.check(summary["worker_process_elapsed_ns"] >= sum(trial["harness_elapsed_ns"] for trial in trials),
                "timing.process_contains_trials", "Worker process duration must contain all trial durations")

    ledgers = {}
    for method in METHODS:
        rows = [row for row in expected_records if row["method"] == method]
        first = next(row for row in rows if row["case_id"] == "case-001")
        build = construction_events if method == "filtered_discriminant" else dict.fromkeys(construction_events, 0)
        ledgers[method] = {
            "verified_answers": sum(row["answer"] is not None for row in rows),
            "budget_exhaustions": sum(row["status"] == "budget_exhausted" for row in rows),
            "one_batch": {"shared_construction_once": build, "setup_isqrt_calls": 100, "online_events": add_events(rows),
                          "verification_events": {key: sum(row["verification"][key] for row in rows)
                                                  for key in ("candidate_checks", "multiplications")}},
            "construction_charged_first_input": {"case_id": "case-001", "status": first["status"],
                "shared_construction_once": build, "setup_isqrt_calls": 1,
                "online_events": first["counts"], "verification_events": first["verification"]}}
    audit.details["independently_reconstructed_summary"] = expected_summary
    audit.details["event_ledger_scope"] = {
        "meaning": "Each ledger is one 100-input pass of one method; setup and verification are separate from online counts",
        "retained_records": 300, "configured_repeated_passes_per_method": 7,
        "configured_method_invocations_across_repetitions": 2100,
        "later_per_case_records_archived": False,
        "construction_attribution": "One shared table construction per pass charged to its only consumer, the filtered method"}
    audit.details["event_ledgers"] = ledgers
    audit.details["timing_arithmetic"] = {
        "repetitions_checked": 7, "retained_case_timings_checked": 300,
        "later_trial_case_timings_retained": False, "recomputed_summary": expected_timing,
        "meaning": "Arithmetic consistency of observations; no timing rerun or performance inference"}


INVARIANTS = [
    "Exactly 100 unique odd 20-bit inputs; each public case contains only case_id and N.",
    "Independent small-prime eligibility, 40/20/40 cohorts, products, and consecutive close controls.",
    "Reconstructed prime pools, generator event ledger, seed sampling, shuffle, and public bytes.",
    "Protocol matches fixed configuration, public bytes, and current worker source SHA-256.",
    "All 300 retained outputs, complete named event vectors, stopping coordinates, and statuses match independent arithmetic.",
    "All 204800 window positions have complete square-set coverage; each exact square passes every modular filter.",
    "Both scans agree on answers, statuses, visited positions, and start/last coordinates.",
    "Withheld-label target coordinates agree with independently determined finite-window coverage.",
    "The retained result digest agrees with independently reconstructed deterministic records.",
    "All per-cohort summaries and answer checks agree with the independent reference.",
    "Construction records 39 cells, 39 reductions, 39 enumeration writes; initialization is separately qualified.",
    "Seven-trial timing summaries are arithmetically correct; first-trial aggregates reconcile with retained case timings.",
    "Frozen source and input artifacts remain unchanged throughout verification."
]
LIMITATIONS = [
    "This audits a completed generated 20-bit fixture; it is not a recovery engine or a cryptographic-size test.",
    "Deliberately selected cohorts are not a representative random-semiprime distribution.",
    "Budget exhaustion concerns only the 2048 declared positions, not existence of factors or other methods.",
    "Counters count named events, not all arithmetic, interpreter work, bit operations, or total computational cost.",
    "The 39 table_writes count enumeration assignments and exclude the initial 39 False cells.",
    "Online totals are per 100-case method pass and exclude 100 setup isqrt calls per method; the worker repeats seven passes.",
    "The exhaustive reference is audit-only and is never a fallback supplied to either recorded scan.",
    "Sampler replay shares standard Python Random, but neither experiment source is imported or executed.",
    "Only the first repetition retains full case records. Later equality checks exist in hashed worker source but are not separately archived.",
    "Timing arithmetic does not establish actual duration, reproducibility, optimized performance, or speedup beyond recorded observations.",
    "Seven trials share one worker process; construction-charged first input is not seven independent process-cold starts.",
    "The first input is a close-prime control, so its observed first-answer time is not representative of all cohorts.",
    "Tuple-container size is not peak method memory; process RSS includes all methods, interpreter state, and retained records.",
    "Hashes establish present consistency, not independently timestamped commitment or execution chronology.",
    "The manifest does not precommit the generator hash; this receipt hashes current source and confirms exact fixture regeneration.",
    "Copied worker, -I, and isolated cwd separate interfaces but do not constitute an operating-system security sandbox.",
    "No new recovery algorithm, complete Lean coverage implementation, general factoring lower bound, or RSA performance claim is tested."
]


def main():
    audit, raw = Audit(), {}
    try:
        if len(sys.argv) != 1:
            raise ValueError("This fixed audit accepts no tuning or target arguments")
        for name in (*ARTIFACTS, *SOURCES):
            raw[name] = (HERE / name).read_bytes()
        docs = {name: json.loads(raw[name]) for name in ARTIFACTS}
        cases, truth = verify_fixture(audit, docs, raw)
        expected_records, indexed = verify_records(audit, docs, raw, cases, truth)
        verify_construction_and_timing(audit, docs, raw, expected_records, indexed, truth)
    except Exception as error:
        audit.check(False, "verification.execution", "Audit could not complete all remaining checks",
                    f"{type(error).__name__}: {error}")
    for name, original in raw.items():
        try:
            audit.equal(sha256((HERE / name).read_bytes()), sha256(original), f"artifact_immutability.{name}")
        except OSError as error:
            audit.check(False, f"artifact_immutability.{name}", "Artifact became unreadable", str(error))
    report = {
        "schema_version": 1, "status": "passed" if not audit.failures else "failed",
        "scope": "Independent verification of one fixed completed noncryptographic 20-bit experiment",
        "checker_sha256": sha256(raw["verify_results.py"]) if "verify_results.py" in raw else None,
        "artifact_sha256": {name: sha256(value) for name, value in raw.items()},
        "checker_environment": {"python": sys.version, "platform": platform.platform()},
        "checks_use_python_assert": False, "assertions_evaluated": audit.assertions,
        "failure_count": len(audit.failures), "failures": audit.failures,
        "asserted_invariants": INVARIANTS if not audit.failures else [],
        "required_invariants": INVARIANTS, "limitations": LIMITATIONS, **audit.details}
    (HERE / "verification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    concise = {"status": report["status"], "assertions_evaluated": audit.assertions,
               "failure_count": len(audit.failures),
               "retained_method_records_rederived": audit.details.get("retained_method_records_rederived"),
               "full_window_soundness": audit.details.get("full_window_soundness"),
               "checker_sha256": report["checker_sha256"], "receipt": "verification.json"}
    if audit.failures:
        concise["failures"] = audit.failures
    print(json.dumps(concise, indent=2, sort_keys=True))
    return int(bool(audit.failures))


if __name__ == "__main__":
    sys.exit(main())
