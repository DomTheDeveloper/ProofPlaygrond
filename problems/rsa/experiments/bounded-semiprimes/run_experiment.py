#!/usr/bin/env python3
"""Generate and run one frozen, bounded semiprime teaching experiment.

No size/budget/filter tuning arguments are provided. Labels stay in this process;
the copied worker receives only the public input JSON on stdin.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
CONFIG = {"max_bits": 20, "position_budget": 2048,
          "filter_moduli": [3, 5, 7, 11, 13]}
SEED = 2026120207


def write(name, value):
    path = HERE / name
    path.write_text(json.dumps(value, indent=2, sort_keys=True)+"\n")
    return path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def generate():
    t0 = time.perf_counter_ns()
    ledger = {"primality_calls": 0, "trial_remainders": 0}

    def prime(n):
        ledger["primality_calls"] += 1
        for d in range(2, math.isqrt(n)+1):
            ledger["trial_remainders"] += 1
            if n % d == 0:
                return False
        return n >= 2

    small = [n for n in range(64, 128) if prime(n)]
    medium = [n for n in range(512, 1024) if prime(n)]
    big = [n for n in range(4096, 8192) if prime(n)]
    close_primes = [p for p in medium if p >= 725]
    all_pairs = {
        "balanced_nonclose": [(p, q) for p, q in itertools.combinations(medium, 2)
                              if q-p > 16],
        "close_controls": [(p, q) for p, q in zip(close_primes, close_primes[1:])
                           if q-p <= 16],
        "unbalanced": list(itertools.product(small, big)),
    }
    counts = {"balanced_nonclose": 40, "close_controls": 20, "unbalanced": 40}
    rng = random.Random(SEED)
    selected = []
    pool_receipts = {}
    for cohort, pairs in all_pairs.items():
        pool = [(p, q) for p, q in pairs if (p*q).bit_length() == 20]
        pool_receipts[cohort] = {"pre_bit_filter_pairs": len(pairs),
                                "eligible_pairs": len(pool),
                                "selected": counts[cohort]}
        if len(pool) < counts[cohort]:
            raise AssertionError("Insufficient candidates; no easier substitution")
        selected.extend({"cohort": cohort, "p": p, "q": q, "N": p*q}
                        for p, q in rng.sample(pool, counts[cohort]))
    rng.shuffle(selected)
    if len({r["N"] for r in selected}) != 100:
        raise AssertionError("Unexpected duplicate product")
    labels = [{"case_id": f"case-{i+1:03d}", **r} for i, r in enumerate(selected)]
    inputs = {"schema_version": 1, "configuration": CONFIG,
              "cases": [{"case_id": r["case_id"], "N": r["N"]} for r in labels]}
    return inputs, {"schema_version": 1, "seed": SEED, "cases": labels,
                    "generation": {**ledger, "pool_receipts": pool_receipts,
                                   "elapsed_ns": time.perf_counter_ns()-t0}}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: post-run verification uses assertions")
    inputs, labels = generate()
    input_path = write("inputs.json", inputs)
    write("ground_truth.json", labels)
    worker_path = HERE / "toy_count_worker.py"
    # This manifest is written before any recovery run, not retrofitted to results.
    manifest = {"schema_version": 1, "public_input_sha256": sha(input_path),
                "worker_sha256": sha(worker_path), "configuration": CONFIG,
                "cohort_sizes": {"balanced_nonclose": 40, "close_controls": 20,
                                 "unbalanced": 40},
                "repetitions": 7, "max_cases": 100,
                "worker_access": "Copied script, isolated cwd, stdin public JSON; no label path passed",
                "scope": "Fixed 20-bit noncryptographic experiment; no performance extrapolation"}
    write("protocol.json", manifest)
    with tempfile.TemporaryDirectory(prefix="bounded-semiprimes-") as temporary:
        isolated = Path(temporary) / "worker.py"
        shutil.copyfile(worker_path, isolated)
        started = time.perf_counter_ns()
        completed = subprocess.run([sys.executable, "-I", str(isolated)],
                                   input=input_path.read_bytes(), cwd=temporary,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   timeout=60, check=True)
        elapsed = time.perf_counter_ns()-started
    result_path = HERE / "results.json"
    result_path.write_bytes(completed.stdout)
    # Freeze raw outcomes before joining labels or producing cohort statistics.
    raw_hash = sha(result_path)
    results = json.loads(completed.stdout)
    truth = {r["case_id"]: r for r in labels["cases"]}
    audit_start = time.perf_counter_ns()
    summary = {}
    verification_checks = 0
    for record in results["records"]:
        label = truth[record["case_id"]]
        assert record["N"] == label["N"]
        if record["answer"] is not None:
            p, q = record["answer"]
            assert 1 < p <= q < record["N"] and p*q == record["N"]
            assert [p, q] == [label["p"], label["q"]]
            verification_checks += 1
        method = record["method"]
        cohort = label["cohort"]
        row = summary.setdefault(method, {}).setdefault(cohort, {
            "cases": 0, "verified": 0, "budget_exhausted": 0,
            "positions": 0, "exact_isqrt_calls": 0,
            "modular_reductions": 0, "trial_remainders": 0,
            "stage_calls": [0]*5, "stage_passes": [0]*5})
        row["cases"] += 1
        row["verified"] += record["status"] == "verified_answer"
        row["budget_exhausted"] += record["status"] == "budget_exhausted"
        for key in ("positions", "exact_isqrt_calls", "modular_reductions", "trial_remainders"):
            row[key] += record["counts"][key]
        for key in ("stage_calls", "stage_passes"):
            row[key] = [a+b for a, b in zip(row[key], record["counts"][key])]
    audit_ns = time.perf_counter_ns()-audit_start
    timing = {}
    for method in summary:
        trials = results["timing_trials"]
        phase_medians = {phase: statistics.median(t["methods"][method][phase] for t in trials)
                         for phase in ("setup", "online", "verify")}
        totals = [sum(t["methods"][method].values()) +
                  (t["build_ns"] if method == "filtered_discriminant" else 0)
                  for t in trials]
        cold_first = [sum(t["first_input"][method].values()) +
                      (t["build_ns"] if method == "filtered_discriminant" else 0)
                      for t in trials]
        timing[method] = {"phase_medians_ns": phase_medians,
                          "cold_batch_median_ns": statistics.median(totals),
                          "cold_batch_min_ns": min(totals), "cold_batch_max_ns": max(totals),
                          "cold_first_input_median_ns": statistics.median(cold_first),
                          "amortized_per_input_ns": statistics.median(totals)/100}
    output = {"schema_version": 1, "results_sha256": raw_hash,
              "public_input_sha256": sha(input_path), "summary": summary,
              "timing": timing, "recovery_output_checks": verification_checks,
              "parent_audit_ns": audit_ns, "worker_process_elapsed_ns": elapsed,
              "raw_results_frozen_before_label_join": True,
              "first_input_case_id": "case-001",
              "first_input_cohort": truth["case-001"]["cohort"],
              "first_input_solved": {m: next(r["status"] == "verified_answer"
                  for r in results["records"] if r["method"] == m
                  and r["case_id"] == "case-001") for m in summary}}
    write("summary.json", output)
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
