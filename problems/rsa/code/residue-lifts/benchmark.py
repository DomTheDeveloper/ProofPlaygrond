#!/usr/bin/env python3
"""Reproduce finite audits and complete fixed-window extraction measurements.

The big-integer kernel inputs are deterministic odd integers coprime to the
chosen period, not claimed RSA keys or primes. Separate small, exact semiprime
tests exercise factor recovery. Timed code receives only public input values.
"""

from __future__ import annotations

import argparse
from bisect import bisect_right
import csv
from datetime import datetime, timezone
import hashlib
import json
from math import gcd, isqrt
import os
from pathlib import Path
import platform
import random
import resource
import statistics
import sys
from time import perf_counter_ns
import tracemalloc

from engine import SharedIndex, Scalar, Segmented, SplitCRT, decode_sum, factor_in_interval, retained_bytes

HERE = Path(__file__).resolve().parent
DEFAULT_OUTPUT = HERE.parent.parent / "artifacts" / "residue-lifts"
SEED = 202612010071
BASES = {
    "prime": (4, 3, 5, 7, 11, 13),
    "powers": (4, 27, 25, 49, 11, 13),
    "wider_prime": (4, 3, 5, 7, 11, 13, 17, 19, 23),
}
METHODS = {"scalar": Scalar, "segmented": Segmented, "split_crt": SplitCRT}
BITS = (32, 128, 512, 1024, 2048)
WIDTHS = (4096, 65536, 1048576)


def digest(values, width):
    h = hashlib.sha256()
    for value in values:
        h.update(value.to_bytes(width, "little"))
    return h.hexdigest()


def elapsed(start):
    return (perf_counter_ns() - start) / 1e9


def environment():
    before = sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None
    pinned, failure = False, None
    if before:
        try:
            os.sched_setaffinity(0, {before[0]})
            pinned = True
        except OSError as exc:
            failure = str(exc)
    model = "unknown"
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.exists():
        for line in cpuinfo.read_text().splitlines():
            if line.startswith("model name"):
                model = line.split(":", 1)[1].strip()
                break
    return {"python": sys.version, "platform": platform.platform(), "cpu_model": model,
            "affinity_before": before, "pinned": pinned, "pin_failure": failure,
            "affinity_during": sorted(os.sched_getaffinity(0)) if before else None,
            "logical_cpus_visible": os.cpu_count(),
            "timing_caveat": "Single pinned process on a shared virtualized host; no RSA-scale extrapolation."}


def source_hashes():
    return {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
            for name in ("engine.py", "benchmark.py")}


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def finite_checks(output):
    started = perf_counter_ns()
    local_classes, unit_parameters = 0, 0
    for m in range(2, 65):
        shared = SharedIndex.build((m,))
        units = [a for a in range(m) if gcd(a, m) == 1]
        for n in units:
            direct = {(a + n * pow(a, -1, m)) % m for a in units}
            assert set(shared.prepare(n).values[0]) == direct
            local_classes += 1
            unit_parameters += len(units)

    rng = random.Random(SEED)
    intervals, scalar_positions, survivors = 0, 0, 0
    base_sets = ((4, 3, 5), (4, 9, 5), (8, 9, 5), (4, 9, 25), (8, 27, 25), (4, 3, 7, 11))
    for moduli in base_sets:
        shared = SharedIndex.build(moduli)
        period = shared.period
        for trial in range(16):
            n = rng.getrandbits(80) | 1
            while gcd(n, period) != 1:
                n += 2
            rows = shared.prepare(n)
            methods = [cls.prepare(rows) for cls in METHODS.values()]
            q = rng.randrange(0, 20)
            windows = [(0, 0), (period - 3, period + 3), (q * period, (q + 3) * period + 19),
                       (q * period + 17, q * period + 221)]
            for low, high in windows:
                reference = [s for s in range(low, high + 1) if rows.accepts(s)]
                for method in methods:
                    assert list(method.candidates(low, high)) == reference
                assert sorted(methods[-1].candidates_unordered(low, high)) == reference
                intervals += 1
                scalar_positions += high - low + 1
                survivors += len(reference)

    # Empty halves, negative-endpoint rejection, and very large offsets.
    for moduli in ((4,), (9,), (2, 9), (4, 27, 25)):
        shared = SharedIndex.build(moduli)
        n = (1 << 2047) + 931
        while gcd(n, shared.period) != 1:
            n += 2
        rows = shared.prepare(n)
        low, high = (1 << 1023) + 123, (1 << 1023) + 1123
        reference = [s for s in range(low, high + 1) if rows.accepts(s)]
        for cls in METHODS.values():
            prepared = cls.prepare(rows)
            assert list(prepared.candidates(low, high)) == reference
            try:
                list(prepared.candidates(-1, 3))
            except ValueError:
                pass
            else:
                raise AssertionError("negative lower endpoint accepted")
        intervals += 1
        scalar_positions += high - low + 1
        survivors += len(reference)

    small_primes = [p for p in range(131, 3001) if prime(p)]
    shared = SharedIndex.build(BASES["powers"])
    pairs, factor_cases = set(), []
    while len(pairs) < 64:
        q = rng.choice(small_primes[:-1])
        choices = [p for p in small_primes if q < p <= 2 * q]
        if not choices:
            continue
        p = rng.choice(choices)
        if (p, q) in pairs:
            continue
        pairs.add((p, q))
        n = p * q
        root = isqrt(4 * n)
        low, high = root + (root * root < 4 * n), isqrt(9 * n // 2)
        statuses = {}
        for name in METHODS:
            result = factor_in_interval(n, low, high, shared, name)
            assert result["status"] == "factored" and result["factors"] == [p, q]
            assert factor_in_interval(n, low, high, shared, name, 0)["status"] == "unknown"
            absent = factor_in_interval(n, p + q + 1, p + q + 101, shared, name)
            assert absent["status"] == "unknown"
            statuses[name] = result
        factor_cases.append({"N": n, "p": p, "q": q, "low": low, "high": high, "results": statuses})
    result = {"all_assertions_passed": True, "local_moduli": "2 through 64 inclusive",
              "unit_product_classes": local_classes, "unit_parameters_enumerated": unit_parameters,
              "complete_interval_cases": intervals, "reference_integer_positions": scalar_positions,
              "reference_survivors": survivors, "small_balanced_semiprime_cases": factor_cases,
              "factor_recoveries": 3 * len(factor_cases), "budget_and_absence_checks": 6 * len(factor_cases),
              "elapsed_seconds": elapsed(started), "source_sha256": source_hashes(),
              "interpretation": "Finite differential audits; general correctness follows from the written proofs."}
    (output / "candidate_checks.json").write_text(json.dumps(result, indent=2) + "\n")
    return {k: v for k, v in result.items() if k != "small_balanced_semiprime_cases"}


def make_inputs():
    rng = random.Random(SEED + 1)
    common_period = SharedIndex.build(BASES["wider_prime"]).period
    items = []
    for bits in BITS:
        n = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        while gcd(n, common_period) != 1:
            n = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        root = isqrt(4 * n)
        low = root + (root * root < 4 * n) + 4 * (n % 1009)
        items.append({"id": f"public-{bits}", "bits": bits, "N": n, "low": low})
    return items


def benchmark_base(name, output, rounds, env):
    started = perf_counter_ns()
    moduli = BASES[name]
    inputs = make_inputs()
    trials, build_times, memory = [], [], []
    references = {}
    for item in inputs:
        rows = SharedIndex.build(moduli).prepare(item["N"])
        all_values = list(Scalar.prepare(rows).candidates(item["low"], item["low"] + max(WIDTHS) - 1))
        for width in WIDTHS:
            high = item["low"] + width - 1
            expected = all_values[:bisect_right(all_values, high)]
            references[item["id"], width] = (expected, digest(expected, max(1, (high.bit_length() + 7) // 8)))
    audit_seconds = elapsed(started)
    for round_id in range(rounds):
        tick = perf_counter_ns()
        shared = SharedIndex.build(moduli)
        build_seconds = elapsed(tick)
        build_times.append(build_seconds)
        for case_index, item in enumerate(inputs):
            names = list(METHODS)
            shift = (round_id + case_index) % len(names)
            names = names[shift:] + names[:shift]
            for method_name in names:
                tick = perf_counter_ns()
                rows = shared.prepare(item["N"])
                prepared = METHODS[method_name].prepare(rows)
                setup_seconds = elapsed(tick)
                retained = retained_bytes((shared, prepared))
                for width in WIDTHS:
                    high = item["low"] + width - 1
                    tick = perf_counter_ns()
                    values = list(prepared.candidates(item["low"], high))
                    online_seconds = elapsed(tick)
                    expected, expected_digest = references[item["id"], width]
                    assert values == expected
                    tick = perf_counter_ns()
                    witnesses = [factors for s in values if (factors := decode_sum(item["N"], s)) is not None]
                    verify_seconds = elapsed(tick)
                    record = {"base": name, "round": round_id, "input_id": item["id"],
                              "bits": item["bits"], "width": width, "method": method_name,
                              "T_build_seconds": build_seconds, "T_setup_seconds": setup_seconds,
                              "T_online_seconds": online_seconds, "T_verify_seconds": verify_seconds,
                              "candidates": len(values), "candidate_sha256": expected_digest,
                              "S_index_retained_python_bytes": retained,
                              "S_output_retained_python_bytes": retained_bytes(values),
                              "full_period_residues": rows.full_residue_count, "period": rows.period,
                              "period_pieces": high // rows.period - item["low"] // rows.period + 1,
                              "verified_factor_pairs": witnesses}
                    if isinstance(prepared, SplitCRT):
                        record.update({"A": len(prepared.alpha), "B": len(prepared.beta),
                                       "split_moduli": [prepared.a_modulus, prepared.b_modulus],
                                       "component_groups": prepared.component_groups})
                    trials.append(record)
            print(f"{name}: round {round_id + 1}/{rounds}, {item['bits']} bits complete", flush=True)

    # A separate allocation audit; never mix tracing overhead into timings.
    item = inputs[-1]
    width = max(WIDTHS)
    for method_name, cls in METHODS.items():
        tracemalloc.start()
        shared = SharedIndex.build(moduli)
        prepared = cls.prepare(shared.prepare(item["N"]))
        values = list(prepared.candidates(item["low"], item["low"] + width - 1))
        current, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        assert values == references[item["id"], width][0]
        memory.append({"input_id": item["id"], "bits": item["bits"], "width": width,
                       "method": method_name, "incremental_current_bytes": current,
                       "S_peak_traced_python_bytes": peak,
                       "scope": "Fresh shared build, per-N setup and complete emitted list; existing interpreter and reference list excluded."})

    summaries = []
    for item in inputs:
        for width in WIDTHS:
            for method_name in METHODS:
                records = [r for r in trials if r["input_id"] == item["id"]
                           and r["width"] == width and r["method"] == method_name]
                first = records[0]
                summary = {key: first[key] for key in ("input_id", "bits", "width", "method", "candidates",
                           "full_period_residues", "period", "period_pieces", "S_index_retained_python_bytes")}
                for phase in ("T_build_seconds", "T_setup_seconds", "T_online_seconds", "T_verify_seconds"):
                    summary["median_" + phase] = statistics.median(r[phase] for r in records)
                summary["median_first_query_seconds"] = statistics.median(sum(r[k] for k in
                    ("T_build_seconds", "T_setup_seconds", "T_online_seconds", "T_verify_seconds")) for r in records)
                if "A" in first:
                    summary.update({key: first[key] for key in ("A", "B", "split_moduli", "component_groups")})
                summaries.append(summary)
    amortization = []
    for method_name in METHODS:
        per_round = []
        for round_id in range(rounds):
            records = [r for r in trials if r["round"] == round_id and r["method"] == method_name]
            total = build_times[round_id]
            for item in inputs:
                local = [r for r in records if r["input_id"] == item["id"]]
                total += local[0]["T_setup_seconds"] + sum(r["T_online_seconds"] + r["T_verify_seconds"] for r in local)
            per_round.append(total)
        amortization.append({"method": method_name, "Q_distinct_inputs": len(inputs),
                             "windows_per_input": len(WIDTHS), "total_seconds_each_round": per_round,
                             "median_total_seconds": statistics.median(per_round),
                             "median_per_input_seconds": statistics.median(per_round) / len(inputs),
                             "meaning": "One shared build, one setup per N, all three nested complete windows per N."})
    result = {"base": name, "moduli": moduli, "block_width": 4096, "rounds": rounds,
              "seed": SEED, "environment": env, "source_sha256": source_hashes(),
              "inputs": inputs, "widths": WIDTHS, "shared_build_seconds": build_times,
              "shared_raw_payload_bytes": SharedIndex.build(moduli).raw_payload_bytes(),
              "correctness_reference_seconds": audit_seconds, "summaries": summaries,
              "trials": trials, "amortization": amortization, "allocation_samples": memory,
              "whole_process_peak_RSS_bytes": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024,
              "total_elapsed_seconds": elapsed(started),
              "scope": "Complete modular candidate reporting in declared fixed windows. Large inputs are coprime odd integers, not claimed semiprimes. Exact-square verification checks every emitted candidate and never changes extraction coverage.",
              "clock": "time.perf_counter_ns; elapsed wall time; independent source hashes and input manifests recorded"}
    (output / f"candidate_{name}.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def combine(output):
    runs = [json.loads((output / f"candidate_{name}.json").read_text()) for name in BASES]
    all_summaries = [{"base": run["base"], **row} for run in runs for row in run["summaries"]]
    fields = ["base", "input_id", "bits", "width", "method", "candidates", "period", "period_pieces",
              "full_period_residues", "median_T_build_seconds", "median_T_setup_seconds", "median_T_online_seconds",
              "median_T_verify_seconds", "median_first_query_seconds", "S_index_retained_python_bytes", "A", "B"]
    with (output / "candidate_summary.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fields, extrasaction="ignore", lineterminator="\n")
        writer.writeheader()
        writer.writerows(all_summaries)
    overview = {"generated_utc": datetime.now(timezone.utc).isoformat(), "source_sha256": source_hashes(),
                "bases": list(BASES), "complete_query_trials": sum(len(run["trials"]) for run in runs),
                "all_ordered_output_comparisons_passed": True,
                "scope": runs[0]["scope"], "environment": runs[0]["environment"],
                "summaries": all_summaries,
                "amortization": [{"base": run["base"], **row} for run in runs for row in run["amortization"]],
                "allocation_samples": [{"base": run["base"], **row} for run in runs for row in run["allocation_samples"]],
                "total_elapsed_seconds_separate_base_runs": sum(run["total_elapsed_seconds"] for run in runs)}
    (output / "candidate_benchmark.json").write_text(json.dumps(overview, indent=2) + "\n")
    return {"complete_query_trials": overview["complete_query_trials"],
            "total_elapsed_seconds": overview["total_elapsed_seconds_separate_base_runs"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--base", choices=tuple(BASES))
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--checks-only", action="store_true")
    parser.add_argument("--combine", action="store_true")
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("rounds must be positive")
    args.output.mkdir(parents=True, exist_ok=True)
    if args.combine:
        print(json.dumps(combine(args.output), indent=2))
        return
    env = environment()
    if args.checks_only:
        print(json.dumps(finite_checks(args.output), indent=2))
        return
    if args.base:
        result = benchmark_base(args.base, args.output, args.rounds, env)
        print(json.dumps({"base": args.base, "trials": len(result["trials"]),
                          "elapsed_seconds": result["total_elapsed_seconds"]}, indent=2))
        return
    print(json.dumps(finite_checks(args.output), indent=2))
    for name in BASES:
        benchmark_base(name, args.output, args.rounds, env)
    print(json.dumps(combine(args.output), indent=2))


if __name__ == "__main__":
    main()
