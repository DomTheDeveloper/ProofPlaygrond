"""Exact synthetic polynomial evaluation over one fixed small finite field.

This implements a classical radix-2 number-theoretic transform and compares
every output with independent Horner evaluation. There is no factorization
routine, unknown modulus, target input, or cryptographic-key interface.
"""

from dataclasses import dataclass
import gc
import hashlib
import json
import math
from pathlib import Path
import platform
import random
import resource
import statistics
import sys
import time
import tracemalloc

MODULUS = 998244353
GENERATOR = 3
MAX_LENGTH = 2048


@dataclass(frozen=True)
class Plan:
    length: int
    root: int
    stages: tuple


def validate_field():
    tests = 0
    for divisor in range(2, math.isqrt(MODULUS) + 1):
        tests += 1
        if MODULUS % divisor == 0:
            raise AssertionError("The fixed modulus is not prime")
    assert MODULUS - 1 == (1 << 23) * 7 * 17
    witnesses = {
        str(prime): pow(GENERATOR, (MODULUS - 1) // prime, MODULUS)
        for prime in (2, 7, 17)
    }
    assert all(value != 1 for value in witnesses.values())
    return {"trial_divisors_checked": tests, "generator_order_witnesses": witnesses}


def build_plan(length):
    if type(length) is not int or not (1 <= length <= MAX_LENGTH) or length & (length - 1):
        raise ValueError("Length must be a power of two from 1 through 2048")
    root = pow(GENERATOR, (MODULUS - 1) // length, MODULUS)
    assert pow(root, length, MODULUS) == 1
    if length > 1:
        assert pow(root, length // 2, MODULUS) == MODULUS - 1
    stages = []
    width = 2
    while width <= length:
        step = pow(root, length // width, MODULUS)
        values = [1]
        for _ in range(1, width // 2):
            values.append(values[-1] * step % MODULUS)
        stages.append(tuple(values))
        width *= 2
    return Plan(length, root, tuple(stages))


def evaluation_points(plan):
    points = [1]
    for _ in range(1, plan.length):
        points.append(points[-1] * plan.root % MODULUS)
    return points


def evaluate_ntt(coefficients, plan):
    if len(coefficients) != plan.length:
        raise ValueError("Coefficient count and plan length differ")
    values = [value % MODULUS for value in coefficients]
    n = plan.length
    reverse_index = 0
    for index in range(1, n):
        bit = n >> 1
        while reverse_index & bit:
            reverse_index ^= bit
            bit >>= 1
        reverse_index ^= bit
        if index < reverse_index:
            values[index], values[reverse_index] = values[reverse_index], values[index]
    width = 2
    for twiddles in plan.stages:
        half = width // 2
        for start in range(0, n, width):
            for offset, twiddle in enumerate(twiddles):
                left = values[start + offset]
                right = values[start + offset + half] * twiddle % MODULUS
                values[start + offset] = (left + right) % MODULUS
                values[start + offset + half] = (left - right) % MODULUS
        width *= 2
    return values


def evaluate_horner(coefficients, points):
    if not coefficients:
        raise ValueError("At least one coefficient is required")
    normalized = [value % MODULUS for value in coefficients]
    leading = normalized[-1]
    tail = normalized[-2::-1]
    outputs = []
    for point in points:
        accumulator = leading
        for coefficient in tail:
            accumulator = (accumulator * point + coefficient) % MODULUS
        outputs.append(accumulator)
    return outputs


def object_bytes(value, seen=None):
    if seen is None:
        seen = set()
    if id(value) in seen:
        return 0
    seen.add(id(value))
    size = sys.getsizeof(value)
    if isinstance(value, dict):
        size += sum(object_bytes(k, seen) + object_bytes(v, seen) for k, v in value.items())
    elif isinstance(value, (tuple, list)):
        size += sum(object_bytes(item, seen) for item in value)
    elif hasattr(value, "__dict__"):
        size += object_bytes(vars(value), seen)
    return size


def bounded_checks():
    rng = random.Random(730114)
    polynomials = points_checked = 0
    for n in (1, 2, 4, 8, 16, 32, 64, 128):
        plan = build_plan(n)
        points = evaluation_points(plan)
        fixtures = [
            [0] * n,
            [3] + [0] * (n - 1),
            [1] * n,
            [0] * (n - 1) + [1],
            [rng.randrange(-MODULUS, 2 * MODULUS) for _ in range(n)],
        ]
        for coefficients in fixtures:
            original = coefficients.copy()
            assert evaluate_ntt(coefficients, plan) == evaluate_horner(coefficients, points)
            assert coefficients == original
            polynomials += 1
            points_checked += n
    rejected = 0
    for invalid in (0, 3, -2, 2049, 4096, True):
        try:
            build_plan(invalid)
        except ValueError:
            rejected += 1
    assert rejected == 6
    return {"small_polynomials": polynomials, "small_point_comparisons": points_checked, "invalid_length_rejections": rejected}


def main():
    start_all = time.perf_counter_ns()
    started = time.perf_counter_ns()
    field_certificate = validate_field()
    field_setup_ns = time.perf_counter_ns() - started
    checks = bounded_checks()
    rng = random.Random(730115)
    cases, rows = [], []
    for n in (256, 512, 1024, 2048):
        started = time.perf_counter_ns()
        coefficients = [rng.randrange(MODULUS) for _ in range(n)]
        coefficients[-1] = rng.randrange(1, MODULUS)
        input_generation_ns = time.perf_counter_ns() - started
        cases.append({"length": n, "coefficients": coefficients})
        started = time.perf_counter_ns()
        plan = build_plan(n)
        build_ns = time.perf_counter_ns() - started
        started = time.perf_counter_ns()
        points = evaluation_points(plan)
        points_ns = time.perf_counter_ns() - started
        timings = {"ntt": [], "horner": []}
        equality_ns = []
        outputs = {}
        for repetition in range(3):
            order = ("ntt", "horner") if repetition % 2 == 0 else ("horner", "ntt")
            for method in order:
                started = time.perf_counter_ns()
                if method == "ntt":
                    outputs[method] = evaluate_ntt(coefficients, plan)
                else:
                    outputs[method] = evaluate_horner(coefficients, points)
                timings[method].append(time.perf_counter_ns() - started)
            started = time.perf_counter_ns()
            assert outputs["ntt"] == outputs["horner"]
            equality_ns.append(time.perf_counter_ns() - started)
        gc.collect()
        tracemalloc.start()
        measured_plan = build_plan(n)
        measured_values = evaluate_ntt(coefficients, measured_plan)
        _, traced_peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        assert measured_values == outputs["horner"]
        del measured_plan, measured_values
        levels = n.bit_length() - 1
        butterflies = n * levels // 2
        ntt_median = statistics.median(timings["ntt"])
        horner_median = statistics.median(timings["horner"])
        first_checked = build_ns + points_ns + timings["ntt"][0] + timings["horner"][0] + equality_ns[0]
        rows.append({
            "length": n, "degree": n - 1, "timing_repetitions": 3,
            "build_plan_ns": build_ns,
            "explicit_points_setup_ns": points_ns,
            "input_generation_ns": input_generation_ns,
            "ntt_eval_ns": timings["ntt"], "horner_eval_ns": timings["horner"],
            "equality_check_ns": equality_ns,
            "ntt_eval_median_ns": ntt_median,
            "horner_eval_median_ns": horner_median,
            "evaluation_time_ratio_horner_over_ntt": horner_median / ntt_median,
            "first_ntt_answer_build_plus_evaluation_ns": build_ns + timings["ntt"][0],
            "first_answer_with_full_horner_reference_ns": first_checked,
            "amortized_three_ntt_answers_build_plus_eval_ns": (build_ns + sum(timings["ntt"])) / 3,
            "amortized_three_fully_checked_answers_ns": (build_ns + points_ns + sum(timings["ntt"]) + sum(timings["horner"]) + sum(equality_ns)) / 3,
            "horner_core_multiplications": n * (n - 1),
            "horner_core_additions": n * (n - 1),
            "horner_core_modular_reductions": n * (n - 1),
            "ntt_core_multiplications": butterflies,
            "ntt_core_additions": 2 * butterflies,
            "ntt_core_modular_reductions": 3 * butterflies,
            "stored_twiddles": n - 1,
            "plan_recurrence_multiplications_excluding_powers": n - 1 - levels,
            "explicit_points_recurrence_multiplications": n - 1,
            "python_plan_deep_bytes": object_bytes(plan),
            "python_input_deep_bytes": object_bytes(coefficients),
            "python_reference_points_deep_bytes": object_bytes(points),
            "python_one_output_deep_bytes": object_bytes(outputs["ntt"]),
            "traced_peak_bytes_plan_build_plus_ntt_eval": traced_peak,
            "all_output_values_equal": True,
            "output_sha256": hashlib.sha256(json.dumps(outputs["ntt"]).encode()).hexdigest(),
        })
    destination = Path(__file__).resolve().parent
    input_path = destination / "polynomial_inputs.json"
    input_path.write_text(json.dumps({"modulus": MODULUS, "cases": cases}, indent=2) + "\n", encoding="utf-8")
    result = {
        "status": "all exact output comparisons passed",
        "scope": "classical synthetic finite-field polynomial evaluation only",
        "modulus": MODULUS, "generator": GENERATOR,
        "field_certificate": field_certificate, "field_validation_ns_once": field_setup_ns,
        "bounded_checks": checks,
        "distinct_benchmark_output_values_compared": sum(row["length"] for row in rows),
        "benchmark_comparisons_including_three_timing_repetitions": 3 * sum(row["length"] for row in rows),
        "rows": rows,
        "cost_notes": {
            "T_build": "Root validation, stage-root powers, and twiddle preparation included in build_plan_ns",
            "T_setup": "Common field validation, explicit reference-point preparation, and input generation reported separately",
            "T_online": "Evaluation includes coefficient normalization, allocation, and bit reversal where applicable",
            "T_verify": "Full independent verification costs Horner evaluation plus list comparison; it remains quadratic",
            "S_index": "Actual Python object size of the stored transform plan; explicit reference-point storage is separate",
            "S_peak": "Incremental traced allocations for plan construction plus evaluation, excluding preexisting coefficients and interpreter; full process peak also reported",
            "first_answer": "Per-row first-answer fields exclude once-only field validation, external input generation, and Python process startup; these exclusions are explicit",
            "amortization": "Only the plan and reference-point list are shared across the three repetitions",
        },
        "limitations": [
            "The root-of-unity evaluation domain is highly structured",
            "This is not a general arbitrary-point multipoint evaluator",
            "No unknown-factor recovery or RSA input was processed",
            "Evaluation speed ratios exclude independent Horner verification",
            "A full Horner-checked workload remains quadratic",
            "The implementation and transform method are not claimed to be novel",
        ],
        "python_version": platform.python_version(),
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "input_sha256": hashlib.sha256(input_path.read_bytes()).hexdigest(),
        "full_process_peak_rss_bytes_linux": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024,
        "complete_experiment_elapsed_ns": time.perf_counter_ns() - start_all,
    }
    (destination / "polynomial_evaluation_results.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": result["status"], "checks": checks,
        "rows": [{key: row[key] for key in (
            "length", "build_plan_ns", "ntt_eval_median_ns", "horner_eval_median_ns",
            "evaluation_time_ratio_horner_over_ntt", "horner_core_multiplications",
            "ntt_core_multiplications", "python_plan_deep_bytes",
            "traced_peak_bytes_plan_build_plus_ntt_eval"
        )} for row in rows],
        "complete_experiment_elapsed_ns": result["complete_experiment_elapsed_ns"],
    }, indent=2))


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("This script runs only its fixed synthetic polynomial experiment")
    main()
