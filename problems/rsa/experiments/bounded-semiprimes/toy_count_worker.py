#!/usr/bin/env python3
"""Fixed, instrumented 20-bit teaching experiment; no cryptographic-size inputs.

Receives the frozen public fixture on stdin. No factors, labels, seed, or generator
are available through this interface. This is an elementary reference comparison,
not an implementation of the full Lean coverage theorem or a new factoring method.
"""
import hashlib
import json
import math
import platform
import resource
import sys
import time

CONFIG = {"max_bits": 20, "position_budget": 2048,
          "filter_moduli": [3, 5, 7, 11, 13]}
REPETITIONS = 7


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True,
                                     separators=(",", ":")).encode()).hexdigest()


def build_tables():
    start = time.perf_counter_ns()
    prepared = []
    divisions = 0
    for m in CONFIG["filter_moduli"]:
        table = [False]*m
        for r in range(m):
            table[(r*r) % m] = True
            divisions += 1
        prepared.append(tuple(table))
    tables = tuple(prepared)
    elapsed = time.perf_counter_ns() - start
    return tables, {"elapsed_ns": elapsed, "table_cells": sum(CONFIG["filter_moduli"]),
                    "enumeration_modular_reductions": divisions,
                    "table_writes": divisions,
                    "table_shallow_container_bytes": sys.getsizeof(tables) +
                        sum(sys.getsizeof(t) for t in tables)}


def blank_counts():
    return {"positions": 0, "discriminant_constructions": 0,
            "exact_isqrt_calls": 0, "square_comparisons": 0,
            "modular_reductions": 0, "table_lookups": 0,
            "trial_remainders": 0, "decode_attempts": 0,
            "stage_calls": [0]*5, "stage_passes": [0]*5}


def run_case(case, method, tables):
    t0 = time.perf_counter_ns()
    N = case["N"]
    counts = blank_counts()
    root = math.isqrt(N)
    start_s = 2*(root + (root*root < N))
    setup_ns = time.perf_counter_ns() - t0
    t1 = time.perf_counter_ns()
    answer = None
    verify_ns = 0
    verification_multiplications = 0
    verified_candidates = 0
    last_s = None

    if method == "trial_reference":
        for d in range(3, root+1, 2):
            counts["trial_remainders"] += 1
            if N % d == 0:
                counts["decode_attempts"] += 1
                p, q = d, N//d
                tv = time.perf_counter_ns()
                product = p*q
                good = 1 < p <= q < N and product == N
                verification_multiplications += 1
                verified_candidates += 1
                verify_ns += time.perf_counter_ns() - tv
                if good:
                    answer = [p, q]
                    break
    else:
        for j in range(CONFIG["position_budget"]):
            s = start_s + 2*j
            last_s = s
            counts["positions"] += 1
            D = s*s - 4*N
            counts["discriminant_constructions"] += 1
            if method == "filtered_discriminant":
                passed = True
                for k, m in enumerate(CONFIG["filter_moduli"]):
                    counts["stage_calls"][k] += 1
                    residue = D % m
                    counts["modular_reductions"] += 1
                    keep = tables[k][residue]
                    counts["table_lookups"] += 1
                    if not keep:
                        passed = False
                        break
                    counts["stage_passes"][k] += 1
                if not passed:
                    continue
            gap = math.isqrt(D)
            counts["exact_isqrt_calls"] += 1
            counts["square_comparisons"] += 1
            if gap*gap != D:
                continue
            counts["decode_attempts"] += 1
            if (s-gap) % 2:
                continue
            p, q = (s-gap)//2, (s+gap)//2
            tv = time.perf_counter_ns()
            product = p*q
            good = 1 < p <= q < N and product == N
            verification_multiplications += 1
            verified_candidates += 1
            verify_ns += time.perf_counter_ns() - tv
            if good:
                answer = [p, q]
                break
    online_ns = time.perf_counter_ns() - t1 - verify_ns
    status = "verified_answer" if answer else (
        "reference_exhausted" if method == "trial_reference" else "budget_exhausted")
    return {"case_id": case["case_id"], "N": N, "method": method,
            "status": status, "answer": answer, "start_s": start_s,
            "last_s": last_s, "setup": {"isqrt_calls": 1}, "counts": counts,
            "verification": {"candidate_checks": verified_candidates,
                             "multiplications": verification_multiplications},
            "timing_ns": {"setup": setup_ns, "online": online_ns,
                          "verify": verify_ns}}


def untimed_record(record):
    return {k: v for k, v in record.items() if k != "timing_ns"}


def main():
    raw = sys.stdin.buffer.read()
    public = json.loads(raw)
    if set(public) != {"schema_version", "configuration", "cases"}:
        raise ValueError("Unexpected public input fields")
    if public["schema_version"] != 1 or public["configuration"] != CONFIG:
        raise ValueError("Only the fixed toy configuration is supported")
    cases = public["cases"]
    if len(cases) != 100 or len({c["N"] for c in cases}) != 100:
        raise ValueError("Expected 100 distinct fixed toy cases")
    for i, case in enumerate(cases):
        if (set(case) != {"case_id", "N"} or case["case_id"] != f"case-{i+1:03d}"
                or type(case["N"]) is not int or case["N"].bit_length() != 20
                or case["N"] % 2 != 1):
            raise ValueError("Worker accepts only odd 20-bit toy products")

    methods = ("trial_reference", "plain_discriminant", "filtered_discriminant")
    baseline = None
    trials = []
    first_build = None
    first_records = None
    for repeat in range(REPETITIONS):
        repeat_start = time.perf_counter_ns()
        tables, build = build_tables()
        records = []
        # Rotate whole-method order to reduce one simple timing-order bias.
        ordered = methods[repeat % 3:] + methods[:repeat % 3]
        for method in ordered:
            records.extend(run_case(case, method, tables) for case in cases)
        records.sort(key=lambda r: (r["method"], r["case_id"]))
        pure = [untimed_record(r) for r in records]
        if baseline is None:
            baseline = digest(pure)
            first_build, first_records = build, records
        elif digest(pure) != baseline:
            raise AssertionError("Deterministic outputs or counters changed")
        trials.append({"build_ns": build["elapsed_ns"],
                       "harness_elapsed_ns": time.perf_counter_ns()-repeat_start,
                       "methods": {method: {
                           phase: sum(r["timing_ns"][phase] for r in records
                                      if r["method"] == method)
                           for phase in ("setup", "online", "verify")}
                           for method in methods},
                       "first_input": {method: next(r["timing_ns"] for r in records
                           if r["method"] == method and r["case_id"] == "case-001")
                           for method in methods}})
    result = {"schema_version": 1, "public_input_sha256": hashlib.sha256(raw).hexdigest(),
              "public_keys": sorted(public), "configuration": CONFIG,
              "deterministic_result_sha256": baseline,
              "repetitions": REPETITIONS, "construction": first_build,
              "records": first_records, "timing_trials": trials,
              "environment": {"python": sys.version, "platform": platform.platform(),
                              "peak_rss_kib_before_serialization": resource.getrusage(
                                  resource.RUSAGE_SELF).ru_maxrss},
              "notes": ["Timings include instrumentation and are not optimized implementation times.",
                        "RSS is the entire worker high-water mark, including all stored records.",
                        "No complete coverage theorem or cryptographic performance claim is tested."]}
    json.dump(result, sys.stdout, indent=2, sort_keys=True)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
