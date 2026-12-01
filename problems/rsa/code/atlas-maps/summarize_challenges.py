#!/usr/bin/env python3
"""Validate and summarize recorded challenge attempts without running a solver.

Reads six completed artifacts, an optional fifth target run, and challenges.txt.
Refuses stale source hashes,
changed inputs, missing targets, any reported factor, incomplete sum windows,
or a broken continuation.  It writes summary.json and summary.csv only after
all validations succeed.  Operation counters are not distinct-state counts.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
import hashlib
import io
import json
from math import isqrt
import os
from pathlib import Path


HERE = Path(__file__).resolve().parent
RSA = HERE.parent.parent
ARTIFACTS = RSA / "artifacts" / "challenge-solver"
NAMES = ("baseline", "attempts", "resumed", "main-portfolio", "checks", "multiplier-comparison")
WRAPPERS = {"code/atlas-maps/solve.py", "code/atlas-maps/geniustree.py"}
CORE_SOURCES = {"code/atlas-maps/"+name for name in
                ("factor_solver.py", "conventional_factors.py", "run_challenges.py", "residues.py")}
CORE_SOURCES |= {"code/residue-lifts/engine.py", "code/residue-lifts/rounded_hints.py"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value, context):
    require(type(value) is int or isinstance(value, str), context+": expected integer")
    if isinstance(value, str):
        require(value.isascii() and value.isdecimal(), context+": invalid decimal")
    return int(value)


def ceil_sqrt(n):
    require(n >= 0, "negative square-root argument")
    r = isqrt(n)
    return r + (r*r != n)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def relative(path, output):
    return Path(os.path.relpath(path, output)).as_posix()


def target_map(rows, context):
    require(len(rows) == 29, context+": expected exactly 29 targets")
    result = {}
    values = set()
    for row in rows:
        label, n = row["label"], integer(row["N"], context+" N")
        require(label not in result and n not in values and n >= 2,
                context+": duplicate or invalid target")
        require(row["bits"] == n.bit_length(), context+": bit-length mismatch")
        result[label] = row
        values.add(n)
    return result


def load_targets(path):
    rows = []
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        label, separator, decimal = line.partition(":")
        require(separator and label.strip(), "invalid challenges.txt line")
        n = integer(decimal.strip(), "challenge input")
        rows.append({"label": label.strip(), "N": str(n), "bits": n.bit_length()})
    target_map(rows, "challenges.txt")
    return sorted(rows, key=lambda row: (row["bits"], row["label"]))


def source_check(report, name, output, sources):
    recorded = report.get("source_sha256", {})
    require(recorded, name+": missing source fingerprints")
    normalized, checked, excluded = {}, {}, {}
    for key, expected in recorded.items():
        key = key.removeprefix("problems/rsa/")
        normalized[key] = expected
        if key in WRAPPERS:
            excluded[key] = "legacy/main wrapper is outside the recorded direct-core route"
            continue
        path = (RSA/key).resolve()
        require(path.is_relative_to(RSA) and path.is_file(), name+": invalid source path "+key)
        actual = digest(path)
        require(actual == expected, name+": stale source fingerprint for "+key)
        sources[path] = actual
        checked[relative(path, output)] = actual
    if name in ("attempts", "resumed"):
        require(CORE_SOURCES <= normalized.keys(), name+": incomplete core source manifest")
    return {"verified": checked, "intentionally_excluded": excluded}


def no_factor(result, context):
    require(result.get("status") == "unknown", context+": outcome is not unknown")
    require(result.get("factors") is None and result.get("p") is None and result.get("q") is None,
            context+": factor fields are populated")
    require(result.get("method") is None, context+": successful method was recorded")


def core_record(row, name, n):
    result = row["result"]
    no_factor(result, name)
    require(integer(result["N"], name+" nested N") == n, name+": nested N mismatch")
    c, coverage, budget = result["counts"], result["coverage"], result["budget"]
    require(c["known_divisors_checked"] == c["hint_candidates_tested"] == 0,
            name+": not an N-only attempt")
    low = integer(coverage["start_sum"], name+" start")
    high = integer(coverage["checked_through"], name+" completed endpoint")
    next_sum = integer(coverage["next_sum"], name+" next sum")
    require(coverage["window_complete"] is True and high == integer(coverage["window_end"], name),
            name+": sum window is incomplete")
    require(high >= low and coverage["positions_covered"] == high-low+1, name+": bad sum coverage")
    require(next_sum == high+1 == integer(result["next_sum"], name), name+": invalid continuation")
    require(coverage["interval_complete"] is False, name+": unexpected exhausted global interval")
    require(coverage["valid_sum_bounds"] == [ceil_sqrt(4*n), n//3+3], name+": invalid odd-factor bounds")
    require(coverage["requested_sum_interval"] is None and
            coverage["search_sum_interval"] == coverage["valid_sum_bounds"],
            name+": unexpected restricted sum interval")
    require(high-low+1 <= budget["sum_positions"], name+": raw position cap exceeded")
    require(c["sum_candidates_tested"] == c["sum_candidates_generated"] <= budget["sum_candidates"],
            name+": inconsistent completed candidate counts")
    stages = {s["stage"]: s for s in result["stages"]}
    require(len(stages) == len(result["stages"]), name+": duplicate stages")
    require(stages["residue_window"]["status"] == "complete", name+": residue stage incomplete")
    for stage in stages.values():
        require(stage["status"] != "factor" and stage.get("witness") is None,
                name+": factor witness present")
        for key, value in stage.get("helper_counts", {}).items():
            require(c[stage["stage"]+"_"+key] == value, name+": helper counter mismatch")
    multiplier = stages["multiplied_fermat"]
    windows = []
    for window in multiplier.get("coverage", []):
        require(window["kind"] == "window" and window["complete"] is True,
                name+": multiplier window incomplete or skipped")
        k, a, z = window["multiplier"], window["low"], window["completed_high"]
        require(window["scale"] == 4 and a == ceil_sqrt(4*k*n), name+": invalid multiplier start")
        require(z == window["requested_high"] and window["next_a"] == z+1,
                name+": invalid multiplier endpoint")
        require(window["raw_positions_covered"] == z-a+1 == budget["multiplier_steps"],
                name+": multiplier raw counter mismatch")
        require(window["tested"] == window["candidates_emitted"], name+": untested multiplier survivor")
        windows.append({"multiplier": k, "low": a, "high": z, "raw_positions": z-a+1,
                        "square_tests": window["tested"]})
    mc = multiplier["helper_counts"]
    require(len({w["multiplier"] for w in windows}) == len(windows), name+": repeated multiplier")
    require(sum(w["raw_positions"] for w in windows) == mc["raw_positions_covered"],
            name+": multiplier coverage total mismatch")
    require(sum(w["square_tests"] for w in windows) == mc["square_tests"],
            name+": multiplier square-test total mismatch")
    require(c["pollard_brent_f_evaluations"] <= budget["rho_steps"], name+": global rho cap exceeded")
    return {"low": low, "high": high, "next": next_sum,
            "candidates": c["sum_candidates_tested"], "counts": c, "stages": stages,
            "moduli": stages["residue_window"]["parameters"]["effective_moduli"], "windows": windows}


def portfolio_record(row, context, *, optional=False):
    result = row["result"]
    no_factor(result, context)
    require(result["verified"] is False and result["primality_proven"] is False,
            context+": unexpected successful/proven flag")
    methods, statuses, reasons = Counter(), Counter(), Counter()
    counts, stage_seconds = Counter(), Counter()
    parameters = {}
    for stage in result["stages"]:
        method = stage["method"]
        allowed = {"lehman", "williams_pplus1"} if optional else {"progression", "brent_rho"}
        require(method in allowed, context+": unexpected portfolio route "+method)
        methods[method] += 1
        stage_seconds[method] += stage["elapsed_seconds"]
        if "status" in stage:
            statuses[method+":"+stage["status"]] += 1
        if "reason" in stage:
            reasons[method+":"+stage["reason"]] += 1
        require(stage.get("pair") is None and stage.get("factors") is None,
                context+": portfolio stage reports factors")
        if method == "progression":
            require(stage["complete_factor_domain"] is False,
                    context+": unexpected progression completeness claim")
            for field in ("blocks", "square_tests", "certified_steps", "attempted_steps"):
                counts["progression_"+field] += stage[field]
        elif method == "brent_rho":
            require(stage["steps"] <= stage["step_limit"], context+": portfolio rho cap exceeded")
            for field in ("steps", "product_multiplications", "gcd_calls", "restarts"):
                counts["rho_"+field] += stage[field]
        elif method == "lehman":
            require(0 <= stage["multipliers_tried"] <= stage["multiplier_limit"],
                    context+": Lehman multiplier cap exceeded")
            require(0 <= stage["square_tests"] <= stage["square_limit"] and
                    stage["window_positions"] == stage["square_tests"],
                    context+": Lehman square/window count mismatch")
            require(stage["reason"] in ("square_budget", "multiplier_budget"),
                    context+": unexpected Lehman termination")
            for field in ("multipliers_tried", "square_tests", "window_positions"):
                counts["lehman_"+field] += stage[field]
            parameters[method] = {key: stage[key] for key in ("multiplier_limit", "square_limit")}
        elif method == "williams_pplus1":
            require(0 <= stage["seeds_tried"] <= len(stage["seeds"]),
                    context+": p+1 seed count exceeds supplied seeds")
            require(stage["lucas_calls"] == stage["gcd_calls"], context+": p+1 Lucas/gcd mismatch")
            for field in ("seeds_tried", "lucas_calls", "ladder_multiplications", "gcd_calls"):
                require(type(stage[field]) is int and stage[field] >= 0, context+": invalid p+1 counter")
                counts["pplus1_"+field] += stage[field]
            parameters[method] = {key: stage[key] for key in ("bound", "seeds", "plan_entries")}
        else:
            raise ValueError(context+": unexpected additional portfolio route "+method)
    answer = {"route_calls": dict(methods), "status_frequencies": dict(statuses),
              "reason_frequencies": dict(reasons), "counts": dict(counts)}
    if optional:
        require(set(methods) == {"lehman", "williams_pplus1"} and sum(methods.values()) == 2,
                context+": optional run must contain exactly the two additional routes")
        answer.update(parameters=parameters, stage_seconds=dict(stage_seconds),
                      timing_scope="Inclusive recorded stage seconds; p+1 plan_seconds is already included.")
    return answer


def summarize(directory):
    snapshots, data, manifest, sources = {}, {}, {}, {}
    has_optional = (directory/"optional-portfolio.json").exists()
    names = NAMES + (("optional-portfolio",) if has_optional else ())
    actual_names = ("baseline", "attempts", "resumed", "main-portfolio")
    if has_optional:
        actual_names += ("optional-portfolio",)
    for name in names:
        path = directory/(name+".json")
        raw = path.read_bytes()
        snapshots[path] = hashlib.sha256(raw).hexdigest()
        data[name] = json.loads(raw)
        manifest[name] = {"path": relative(path, directory), "sha256": snapshots[path]}
    input_path = RSA/"challenges.txt"
    targets = load_targets(input_path)
    snapshots[input_path] = digest(input_path)
    expected = {row["label"]: row["N"] for row in targets}
    actual = {}
    for name in actual_names:
        report = data[name]
        require(report["status"] == "no_factor_within_declared_work", name+": incomplete or successful run")
        require(report["target_count"] == 29 and not report.get("success"), name+": invalid run scope")
        actual[name] = target_map(report["results"], name)
        require({label: str(integer(row["N"], name)) for label, row in actual[name].items()} == expected,
                name+": labels/N do not match challenges.txt")
        if name != "baseline":
            require(report["source_unchanged_during_run"] is True, name+": source changed during run")
            require(report["input_sha256"] == snapshots[input_path], name+": stale input fingerprint")
    for name in names[1:]:
        manifest[name]["source_validation"] = source_check(data[name], name, directory, sources)
    manifest["baseline"]["historical_source_commit"] = data["baseline"]["base_commit"]
    manifest["baseline"]["source_validation"] = "Historical baseline has a commit identifier, not per-file digests."
    require(data["attempts"]["resume_source"] is None, "first core run unexpectedly resumed")
    require(Path(data["resumed"]["resume_source"]).name == "attempts.json", "wrong resume source")
    for name in ("baseline", "attempts", "resumed"):
        batch = data[name]["batch_gcd"]
        require(batch["pairs_tested"] == 29*28//2 and batch["proper_factors"] == 0,
                name+": batch-gcd record mismatch")

    rows, totals = [], Counter()
    stage_reasons, portfolio_calls, portfolio_statuses, portfolio_reasons = Counter(), Counter(), Counter(), Counter()
    optional_counts, optional_calls, optional_statuses, optional_reasons = Counter(), Counter(), Counter(), Counter()
    if has_optional:
        options = data["optional-portfolio"]["options"]
        require(options["lehman_multipliers"] > 0 and options["lehman_squares"] > 0 and
                options["pplus1_bound"] >= 2, "optional run did not enable the additional routes")
        require(all(options[key] == 0 for key in
                    ("fermat_steps", "progression_blocks", "progression_squares", "sum_blocks",
                     "sum_candidates", "pminus1_bound", "rho_steps")),
                "optional run repeated another enabled search route")
    for target in targets:
        label, n = target["label"], int(target["N"])
        require(n % 2 == 1, label+": odd-target bound required")
        base = actual["baseline"][label]
        b = base["sum_window"]
        require(b["complete"] is True and b["status"] == "unknown", label+": baseline incomplete")
        require(base["trial"]["proper_factors"] == 0 and base["legacy_solve"]["status"] == "unknown",
                label+": baseline outcome mismatch")
        require(base["legacy_solve"].get("minus3", {}).get("factor_pair") is None,
                label+": baseline contains a factor pair")
        require(base["legacy_solve"].get("two_squares", {}).get("obstructing_divisor") is None,
                label+": baseline contains a divisor")
        a = core_record(actual["attempts"][label], "attempts/"+label, n)
        r = core_record(actual["resumed"][label], "resumed/"+label, n)
        origin, b_low, b_high = ceil_sqrt(4*n), integer(b["low"], label), integer(b["high"], label)
        require(b_low == a["low"] == origin and b_low <= b_high <= a["high"],
                label+": baseline is not the repeated initial prefix")
        require(b_high-b_low+1 == data["baseline"]["parameters"]["sum_window_positions"],
                label+": baseline span mismatch")
        require(r["low"] == a["next"] == a["high"]+1, label+": continuation is not exactly adjacent")
        require(list(b["effective_moduli"]) == a["moduli"] == r["moduli"],
                label+": sum predicates differ; cannot deduplicate candidates")
        require(0 <= b["candidates_tested"] <= a["candidates"], label+": baseline candidate count impossible")
        require(not r["windows"] and r["counts"]["pollard_brent_f_evaluations"] == 0 and
                r["counts"]["pollard_pm1_pow_calls"] == 0, label+": resumed methods unexpectedly repeated")
        next_sum = r["next"]
        bound = ceil_sqrt(next_sum*next_sum-4*n)
        require((bound-1)**2 < next_sum*next_sum-4*n <= bound*bound,
                label+": gap lower-bound rounding failed")
        core_counts = Counter(a["counts"])+Counter(r["counts"])
        unique_positions = next_sum-origin
        unique_candidates = a["candidates"]+r["candidates"]
        pc = portfolio_record(actual["main-portfolio"][label], "main-portfolio/"+label)
        portfolio_calls.update(pc["route_calls"])
        portfolio_statuses.update(pc["status_frequencies"])
        portfolio_reasons.update(pc["reason_frequencies"])
        for run, parsed in (("attempts", a), ("resumed", r)):
            for stage in parsed["stages"].values():
                stage_reasons[run+":"+stage["stage"]+":"+stage["reason"]] += 1
        k1 = [w for w in a["windows"] if w["multiplier"] == 1]
        require(len(k1) <= 1 and all(origin <= w["low"] <= w["high"] < next_sum for w in k1),
                label+": multiplier-one overlap unexpected")
        counts = {
            "unique_sum_positions": unique_positions,
            "unique_sum_candidates_tested": unique_candidates,
            "executed_sum_positions": unique_positions+b_high-b_low+1,
            "executed_sum_candidates_tested": unique_candidates+b["candidates_tested"],
            "repeated_baseline_positions": b_high-b_low+1,
            "repeated_baseline_candidates": b["candidates_tested"],
            "baseline_trial_prime_tests": base["trial"]["primes_tested"],
            "core_trial_odd_divisions": core_counts["trial_divisions"],
            "multiplier_windows": len(a["windows"]),
            "multiplier_raw_coordinate_positions": sum(w["raw_positions"] for w in a["windows"]),
            "multiplier_k1_positions_already_in_sum_prefix": sum(w["raw_positions"] for w in k1),
            "additional_multiplier_k_gt_1_positions": sum(w["raw_positions"] for w in a["windows"] if w["multiplier"] > 1),
            "multiplier_square_tests": core_counts["multiplied_fermat_square_tests"],
            "core_rho_evaluations": core_counts["pollard_brent_f_evaluations"],
            "portfolio_rho_evaluations": pc["counts"].get("rho_steps", 0),
            "pm1_pow_calls": core_counts["pollard_pm1_pow_calls"],
            "pm1_pow_exponent_bits": core_counts["pollard_pm1_pow_exponent_bits"],
            "pm1_prime_powers_applied": core_counts["pollard_pm1_prime_powers_applied"],
            "pm1_bases_started": core_counts["pollard_pm1_bases_started"],
            "portfolio_progression_blocks": pc["counts"].get("progression_blocks", 0),
            "portfolio_progression_square_tests": pc["counts"].get("progression_square_tests", 0),
        }
        counts["rho_evaluations_executed"] = counts["core_rho_evaluations"]+counts["portfolio_rho_evaluations"]
        totals.update(counts)
        timings = {name+"_wall_ns": actual[name][label]["wall_ns"]
                   for name in ("attempts", "resumed", "main-portfolio")}
        timings["baseline_observed_components_ns"] = (
            base["trial"]["elapsed_ns"]+base["legacy_solve"]["process_wall_ns"]+
            b["setup_ns"]+b["extraction_and_verification_ns"])
        rows.append({"label": label, "N": str(n), "bits": n.bit_length(), "status": "unknown",
                     "records": {name: {"path": name+".json", "label": label}
                                 for name in actual_names},
                     "counts": counts, "timings": timings, "portfolio": pc,
                     "sum_prefix": {"verified_contiguous": True, "first_sum": str(origin),
                                    "last_checked_sum": str(next_sum-1), "next_sum": str(next_sum),
                                    "gap_lower_bound": str(bound), "gap_lower_bound_bits": bound.bit_length(),
                                    "remaining_safe_sum_interval": [str(next_sum), str(n//3+3)],
                                    "segments": [{"source": name+".json", "low": str(parsed["low"]),
                                                  "high": str(parsed["high"]), "candidates": parsed["candidates"]}
                                                 for name, parsed in (("attempts", a), ("resumed", r))]}})
        if has_optional:
            op = portfolio_record(actual["optional-portfolio"][label], "optional-portfolio/"+label,
                                  optional=True)
            if op["counts"]["lehman_multipliers_tried"] == 1:
                repeated = op["counts"]["lehman_window_positions"]
                require(repeated <= unique_positions, label+": Lehman k=1 extends beyond the existing prefix")
                op["counts"]["lehman_k1_positions_already_in_sum_prefix"] = repeated
                op["coverage_note"] = (
                    "Only multiplier k=1 was reached; its consecutive A positions start at ceil(sqrt(4N)) "
                    "and all lie within the previously completed sum prefix. No new sum exclusion follows."
                )
            optional_counts.update(op["counts"])
            optional_calls.update(op["route_calls"])
            optional_statuses.update(op["status_frequencies"])
            optional_reasons.update(op["reason_frequencies"])
            rows[-1]["optional_portfolio"] = op
            rows[-1]["optional_wall_ns"] = actual["optional-portfolio"][label]["wall_ns"]

    checks = data["checks"]
    require(checks["passed"] is True and checks["complete_validation"] is True and
            all(item["passed"] is True for item in checks["functional_checks"]), "validation checks failed")
    require(any(item["name"] == "source_files_stable_during_run" for item in checks["functional_checks"]),
            "checks did not verify source stability")
    target_ns = {int(value) for value in expected.values()}
    heldout = checks["heldout"]["cases"]
    require(all(int(item["N"]) not in target_ns for item in heldout), "heldout/control target overlap")
    comparisons = []
    for item in data["multiplier-comparison"]["records"]:
        require(int(item["input"]["N"]) not in target_ns, "synthetic benchmark contains actual target")
        require(item["scalar"]["coverage_complete"] and item["sieved"]["coverage_complete"],
                "synthetic multiplier benchmark incomplete")
        comparisons.append({"bits": item["input"]["bit_length"],
                            "scalar_square_tests": item["scalar"]["counts"]["square_tests"],
                            "sieved_square_tests": item["sieved"]["counts"]["square_tests"],
                            "cold_speedup": item["cold_speedup"],
                            "warm_median_speedup": item["warm_median_speedup"]})
    sources[Path(__file__).resolve()] = digest(Path(__file__))
    stage_timings = {}
    for name in ("attempts", "resumed"):
        elapsed = Counter()
        target_wall = 0
        for row in data[name]["results"]:
            measurements = row["result"]["measurements"]
            measured = sum(stage["inclusive_ns"] for stage in measurements["stages"])
            require(measured <= measurements["elapsed_ns"] <= row["wall_ns"],
                    name+": inclusive stage times exceed their enclosing call")
            target_wall += row["wall_ns"]
            for stage in measurements["stages"]:
                elapsed[stage["stage"]] += stage["inclusive_ns"]
        process_wall = data[name]["whole_process_elapsed_ns"]
        require(target_wall <= process_wall, name+": target calls exceed recorded process duration")
        stage_timings[name] = {
            "sum_target_wall_ns": target_wall,
            "process_wall_ns": process_wall,
            "inclusive_stage_ns": dict(elapsed),
            "fraction_of_target_call_time": {key: value/target_wall for key, value in elapsed.items()},
            "fraction_of_process_time": {key: value/process_wall for key, value in elapsed.items()},
            "pminus1_plus_rho_ns": elapsed["pollard_pm1"]+elapsed["pollard_brent"],
            "pminus1_plus_rho_fraction_of_process_time":
                (elapsed["pollard_pm1"]+elapsed["pollard_brent"])/process_wall,
            "scope": "Only disjoint inclusive top-level stage intervals are summed; nested residue/verification subtimings are excluded. process_wall_ns denotes the recorded runner duration, excluding interpreter startup and CLI parsing.",
        }
    for name in ("main-portfolio",) + (("optional-portfolio",) if has_optional else ()):
        portfolio_stage_seconds = Counter()
        for row in data[name]["results"]:
            for stage in row["result"]["stages"]:
                portfolio_stage_seconds[stage["method"]] += stage["elapsed_seconds"]
        stage_timings[name] = {
            "reported_stage_seconds": dict(portfolio_stage_seconds),
            "fraction_of_process_time": {key: value/(data[name]["whole_process_elapsed_ns"]/1e9)
                                         for key, value in portfolio_stage_seconds.items()},
            "scope": "Top-level recorded float seconds only; nested plan_seconds is excluded. Denominator is the recorded runner duration, starting after module imports and excluding interpreter startup/CLI parsing.",
        }
    summary = {
        "schema": "challenge-summary-v1", "status": "no_factor_within_recorded_work", "target_count": 29,
        "scope": "Summary of completed recorded attempts only. No solver was run to build this summary.",
        "mathematics": (
            "For any proper factor pair p*q=N, s=p+q >= ceil(sqrt(4N)). A verified contiguous "
            "prefix excludes every s below next_sum, so |p-q|^2=s^2-4N >= next_sum^2-4N. "
            "Therefore |p-q| >= ceil(sqrt(next_sum^2-4N)). This excludes only the recorded "
            "near-diagonal factor-sum interval and makes no failure claim outside it."
        ),
        "counting": (
            "The baseline repeats an initial prefix of attempts and is excluded from unique sum totals. "
            "Attempts and resumed are exactly adjacent and use the same predicate. Multiplier coordinates "
            "are counted separately by (k,A); k=1 repeats part of the sum prefix and is excluded from "
            "additional k>1 positions. Rho and p-1 counts are executed operations, not distinct states. "
            "Top-level and nested helper counters are cross-checked, never added to each other."
        ),
        "inputs": {"path": relative(input_path, directory), "sha256": snapshots[input_path]},
        "source_manifest": manifest,
        "current_source_sha256": {relative(path, directory): value for path, value in sorted(sources.items())},
        "totals": dict(totals),
        "batch_gcd": {"unique_target_pairs": 406, "recorded_pair_tests":
                      sum(data[name]["batch_gcd"]["pairs_tested"] for name in ("baseline", "attempts", "resumed"))},
        "run_timings_ns": {"baseline": data["baseline"]["elapsed_ns"],
                           **{name: data[name]["whole_process_elapsed_ns"]
                              for name in actual_names if name != "baseline"}},
        "timing_scope": "Recorded runner durations and per-target rows, excluding interpreter startup and CLI parsing. Core runner timing begins before its factor-module import; portfolio runner timing begins after imports. Inclusive verification/plan subtimings are not added again. Shared host, one recorded pass per final run.",
        "measured_stage_timings": stage_timings,
        "core_stage_reason_frequencies": dict(sorted(stage_reasons.items())),
        "portfolio": {"route_calls": dict(portfolio_calls), "status_frequencies": dict(portfolio_statuses),
                      "reason_frequencies": dict(portfolio_reasons),
                      "note": "Progression status is read from stage.status. Unsearched heuristic domains do not enlarge the certified sum prefix."},
        "controls": {"checks_path": "checks.json", "functional_checks": len(checks["functional_checks"]),
                     "heldout_statuses": dict(Counter(item["status"] for item in heldout)),
                     "heldout_scope": checks["heldout"]["prime_validation"],
                     "multiplier_comparison_path": "multiplier-comparison.json",
                     "multiplier_comparisons": comparisons,
                     "note": "Constructed tests and synthetic benchmarks are separate from actual challenge results."},
        "results": rows,
    }
    if has_optional:
        summary["optional_portfolio"] = {
            "path": "optional-portfolio.json", "options": data["optional-portfolio"]["options"],
            "route_calls": dict(optional_calls), "status_frequencies": dict(optional_statuses),
            "reason_frequencies": dict(optional_reasons), "counts": dict(optional_counts),
            "recorded_runner_elapsed_ns": data["optional-portfolio"]["whole_process_elapsed_ns"],
            "timings": stage_timings["optional-portfolio"],
            "lehman_entirely_within_existing_sum_prefix":
                optional_counts["lehman_k1_positions_already_in_sum_prefix"] == optional_counts["lehman_window_positions"],
            "scope": "Additional bounded routes only. Counts stay separate from existing totals and do not enlarge the certified sum prefix. Missing stage reason fields are not invented.",
        }
    csv_rows = [{"label": row["label"], "N": row["N"], "bits": row["bits"], "status": row["status"],
                 **row["counts"], "next_sum": row["sum_prefix"]["next_sum"],
                 "gap_lower_bound": row["sum_prefix"]["gap_lower_bound"],
                 "gap_lower_bound_bits": row["sum_prefix"]["gap_lower_bound_bits"], **row["timings"],
                 **({"optional_"+key: value for key, value in row["optional_portfolio"]["counts"].items()}
                    if has_optional else {}),
                 **({"optional_wall_ns": row["optional_wall_ns"]} if has_optional else {})}
                for row in rows]
    buffer = io.StringIO(newline="")
    writer = csv.DictWriter(buffer, fieldnames=list(csv_rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(csv_rows)
    csv_text = buffer.getvalue()
    summary["csv"] = {"path": "summary.csv", "sha256": hashlib.sha256(csv_text.encode()).hexdigest()}
    for path, expected_hash in {**snapshots, **sources}.items():
        require(digest(path) == expected_hash, "input/source changed while summarizing: "+str(path))
    for name, text in (("summary.csv", csv_text), ("summary.json", json.dumps(summary, indent=2)+"\n")):
        path = directory/name
        temporary = path.with_suffix(path.suffix+".tmp")
        temporary.write_text(text)
        temporary.replace(path)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifacts", type=Path, default=ARTIFACTS)
    args = parser.parse_args()
    summary = summarize(args.artifacts.resolve())
    print(json.dumps({"status": summary["status"], "targets": summary["target_count"],
                      "totals": summary["totals"], "run_timings_ns": summary["run_timings_ns"]}, indent=2))


if __name__ == "__main__":
    main()
