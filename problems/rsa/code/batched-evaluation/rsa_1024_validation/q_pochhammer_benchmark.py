"""Run the previously frozen bounded algebra plan; no factor search."""
from __future__ import annotations

import gc
from hashlib import sha256
import json
from pathlib import Path
import platform
from statistics import median
import sys
from time import perf_counter_ns

from q_pochhammer import (
    GeometricCounts, OperationCounts, PochhammerCounts,
    q_pochhammer_value, streamed_pochhammer_value,
)

HERE = Path(__file__).resolve().parent


def main() -> None:
    plan_path = HERE / "q_pochhammer_plan.json"
    plan = json.loads(plan_path.read_text())
    N, A, q = plan["N"], plan["A"], plan["q"]
    methods = {"implicit_block_product": q_pochhammer_value,
               "streamed_product": streamed_pochhammer_value}
    rows = []
    gc_was_enabled = gc.isenabled()
    gc.disable()
    try:
        for K in plan["lengths"]:
            # The warmup verifies equality and populates no persistent cache.
            expected = None
            for method in methods.values():
                for _ in range(plan["warmups_per_method_per_length"]):
                    value = method(N, A, q, K)
                    if expected is None:
                        expected = value
                    assert value == expected
            times = {name: [] for name in methods}
            for repetition in range(plan["repetitions"]):
                names = list(methods)
                if repetition % 2:
                    names.reverse()
                for name in names:
                    start = perf_counter_ns()
                    value = methods[name](N, A, q, K)
                    elapsed = perf_counter_ns() - start
                    assert value == expected
                    times[name].append(elapsed)
            medians = {name: median(values) for name, values in times.items()}
            rows.append({
                "K": K, "result": expected, "times_ns": times,
                "median_ns": medians,
                "streaming_over_implicit": medians["streamed_product"] / medians["implicit_block_product"],
            })
    finally:
        if gc_was_enabled:
            gc.enable()

    # Operation counts are collected only after every timing is complete.
    for row in rows:
        arithmetic, geometric, product = OperationCounts(), GeometricCounts(), PochhammerCounts()
        assert q_pochhammer_value(N, A, q, row["K"], kernel_stats=arithmetic,
                                 geometric_stats=geometric, stats=product) == row["result"]
        row["kernel_counts"] = arithmetic.to_dict()
        row["geometric_counts"] = geometric.to_dict()
        row["pochhammer_counts"] = product.to_dict()
        row["streamed_recurrence_products"] = 2*row["K"]-1
    sources = [HERE / "q_pochhammer.py", HERE / "q_pochhammer_benchmark.py",
               HERE.parent / "evaluator_batch" / "batch_kernel.py",
               HERE.parent / "evaluator_batch" / "geometric_batch.py"]
    result = {
        "author": "Dom the Developer", "scope": plan["purpose"],
        "plan": plan, "plan_sha256": sha256(plan_path.read_bytes()).hexdigest(),
        "python": sys.version, "platform": platform.platform(),
        "timed_gc_enabled": False, "all_results_match": True,
        "source_sha256": {str(path.relative_to(HERE.parent)): sha256(path.read_bytes()).hexdigest()
                          for path in sources},
        "rows": rows,
    }
    (HERE / "q_pochhammer_benchmark.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps([
        {"K": row["K"],
         "implicit_ms": row["median_ns"]["implicit_block_product"]/1e6,
         "streamed_ms": row["median_ns"]["streamed_product"]/1e6,
         "streaming_over_implicit": row["streaming_over_implicit"]}
        for row in rows
    ], indent=2))


if __name__ == "__main__":
    main()
