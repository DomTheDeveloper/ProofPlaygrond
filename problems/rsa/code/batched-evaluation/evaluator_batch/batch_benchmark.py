"""Matched, complete-call timings on 48 fixed synthetic semiprimes <=2^40."""
from pathlib import Path
import gc, hashlib, importlib.util, json, platform, random, statistics, sys, time, tracemalloc
from math import gcd, isqrt
import batch_kernel as batch

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "evaluator_joint"
BASE_HASH = "f115607d0b0605cd16f6ce31101f89249808295c58568948cc05da4f00cd89be"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

assert digest(BASE / "joint_evaluator.py") == BASE_HASH
spec = importlib.util.spec_from_file_location("frozen_joint_baseline", BASE / "joint_evaluator.py")
joint = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = joint
spec.loader.exec_module(joint)

def domain(n):
    if not isinstance(n, int) or isinstance(n, bool) or not 2 <= n <= 1 << 40:
        raise ValueError("Require integer 2 <= N <= 2^40.")

def streamed_factorial(n):
    domain(n)
    value = 1
    for integer in range(2, isqrt(n) + 1):
        value = value * integer % n
    return gcd(value, n)

def rational_blocks(n):
    return joint.joint_pointwise(n, adaptive=True) - 1

def trial_division(n):
    domain(n)
    if n % 2 == 0:
        return 2
    for divisor in range(3, isqrt(n) + 1, 2):
        if n % divisor == 0:
            return divisor
    return n

METHODS = {"batch_factorial": batch.semiprime_small_factor,
           "stream_factorial": streamed_factorial,
           "rational_blocks": rational_blocks, "trial_division": trial_division}

def dimensions(n):
    m = isqrt(n)
    b = isqrt(m)
    b += b * b < m
    blocks, tail = divmod(m, b)
    return {"m": m, "degree": b, "points": blocks, "tail": tail}

def run():
    cases = json.loads((BASE / "synthetic_inputs.json").read_text())
    assert len(cases) == 48
    before_hash = digest(HERE / "batch_kernel.py")
    rng = random.Random(20261201)
    ordered = list(cases)
    rng.shuffle(ordered)
    names, rows = list(METHODS), []
    enabled = gc.isenabled()
    gc.disable()
    try:
        for case in ordered:
            n, expected = case["N"], min(case["p"], case["q"])
            assert case["p"] * case["q"] == n
            for name in names:
                assert METHODS[name](n) == expected
            times = {name: [] for name in names}
            for repetition in range(5):
                order = list(names)
                rng.shuffle(order)
                for name in order:
                    begin = time.perf_counter_ns()
                    value = METHODS[name](n)
                    elapsed = time.perf_counter_ns() - begin
                    assert value == expected, (name, n, value, expected)
                    times[name].append(elapsed)
            rows.append({"N": n, "bits": case["bits"], "verified_q": expected,
                         "dimensions": dimensions(n), "times_ns": times,
                         "median_ns": {name: statistics.median(times[name]) for name in names}})
    finally:
        if enabled:
            gc.enable()
    rows.sort(key=lambda row: (row["bits"], row["N"]))
    summaries = []
    for bits in (20, 24, 28, 32, 36, 40):
        cohort = [row for row in rows if row["bits"] == bits]
        assert len(cohort) == 8
        medians = {name: statistics.median(row["median_ns"][name] for row in cohort) / 1e6 for name in names}
        paired = {}
        for control in names[1:]:
            ratios = [row["median_ns"][control] / row["median_ns"]["batch_factorial"] for row in cohort]
            paired[control] = {"median_control_over_batch": statistics.median(ratios),
                               "batch_faster_inputs": sum(ratio > 1 for ratio in ratios),
                               "ratio_of_cohort_medians": medians[control] / medians["batch_factorial"]}
        summaries.append({"bits": bits, "inputs": len(cohort), "median_ms": medians, "paired": paired})
    counts = []
    for case in cases:
        stats = batch.OperationCounts()
        value = batch.semiprime_small_factor(case["N"], stats=stats)
        assert value == min(case["p"], case["q"])
        counts.append({"N": case["N"], "bits": case["bits"], "counts": stats.to_dict()})
    sample = next(case for case in cases if case["N"] == 692150930777)
    traced = {}
    for name, function in METHODS.items():
        gc.collect()
        tracemalloc.start()
        try:
            value = function(sample["N"])
            current, peak = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        assert value == min(sample["p"], sample["q"])
        traced[name] = {"current_bytes": current, "peak_bytes": peak}
    assert digest(HERE / "batch_kernel.py") == before_hash, "Kernel changed during benchmark"
    assert digest(BASE / "joint_evaluator.py") == BASE_HASH
    return {
        "status": "completed_and_verified", "python": sys.version,
        "platform": platform.platform(), "repeats": 5, "inputs": len(cases),
        "seed": 20261201, "scope": "synthetic semiprimes with N <= 2^40",
        "timing_unit": "nanoseconds in raw arrays; milliseconds in cohort summaries",
        "timing_policy": "Complete fresh N-only calls; construction, arithmetic and disposal included. No counters. GC disabled uniformly. Five shuffled repetitions and one untimed call per input and method.",
        "excluded": "Imports, input loading, external verification, warmup, diagnostics, and separate allocation tracing.",
        "summary_policy": "Median of eight per-input medians; descriptive single-host results without confidence intervals or asymptotic inference.",
        "memory_policy": "Traced Python allocations measured separately; not process RSS.",
        "source_sha256": {"batch_kernel.py": before_hash,
                          "batch_benchmark.py": digest(Path(__file__)),
                          "joint_evaluator.py": BASE_HASH,
                          "synthetic_inputs.json": digest(BASE / "synthetic_inputs.json"),
                          "experiment_plan.json": digest(HERE / "experiment_plan.json")},
        "cohorts": summaries, "cases": rows, "operation_counts": counts,
        "memory_sample": {"N": sample["N"], "measurements": traced},
        "worked_example": {"N": sample["N"], "dimensions": dimensions(sample["N"]),
                           "factorial_residue": batch.factorial_mod_batched(sample["N"]),
                           "q": sample["q"], "p": sample["p"], "G": sample["G"]},
    }

if __name__ == "__main__":
    report = run()
    (HERE / "batch_benchmark.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "cohorts": report["cohorts"],
                      "memory_sample": report["memory_sample"],
                      "worked_example": report["worked_example"]}, indent=2))
