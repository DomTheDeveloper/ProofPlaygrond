#!/usr/bin/env python3
"""Test the canonical portfolio's additional routes; stop at a verified split.

By default this records the automatic progression domains and N-seeded rho walks.
With --optional it instead tests the newly available Lehman and Williams p+1
routes with explicit, finite budgets.
The accompanying experiment README explains why the other default stages were
already covered on this specific cohort. No archived factor labels are read.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
from time import perf_counter_ns

from factor_portfolio import factor_integer
from run_challenges import HERE, RSA, DEFAULT_TARGETS, hardware, load_targets


OPTIONS = {
    "fermat_steps": 0,
    "progression_blocks": 256,
    "progression_squares": 16,
    "sum_blocks": 0,
    "sum_candidates": 0,
    "pminus1_bound": 0,
    "rho_steps": 50000,
    "rho_restarts": 4,
}

OPTIONAL_OPTIONS = {**dict.fromkeys(OPTIONS, 0), "lehman_multipliers": 64,
                    "lehman_squares": 65536, "pplus1_bound": 10000}


def source_hashes():
    names = ("run_portfolio_challenges.py", "run_challenges.py",
             "factor_portfolio.py", "progression_fibers.py",
             "power_fiber_search.py", "power_congruences.py", "residues.py")
    return {str((HERE / name).relative_to(RSA)):
            sha256((HERE / name).read_bytes()).hexdigest() for name in names}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets", type=Path, default=DEFAULT_TARGETS)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--optional", action="store_true",
                        help="test bounded Lehman and Williams p+1 instead of progression/rho")
    args = parser.parse_args()
    options = OPTIONAL_OPTIONS if args.optional else OPTIONS
    if args.output is None:
        name = "optional-portfolio.json" if args.optional else "main-portfolio.json"
        args.output = RSA / "artifacts/challenge-solver" / name
    if args.cpu is not None:
        if not hasattr(os, "sched_getaffinity") or args.cpu not in os.sched_getaffinity(0):
            parser.error("requested CPU is not in the permitted affinity")
        os.sched_setaffinity(0, {args.cpu})
    start = perf_counter_ns()
    targets = load_targets(args.targets)
    before = source_hashes()
    report = {
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "status": "running", "options": options,
        "scope": ("Optional N-only Lehman and Williams p+1 routes; stop on first verified proper factor."
                  if args.optional else
                  "Additional N-only automatic progression domains and distinct N-seeded Brent walks; stop on first verified proper factor."),
        "input_sha256": sha256(args.targets.read_bytes()).hexdigest(),
        "source_sha256": before, "environment": hardware(),
        "target_count": len(targets), "results": [],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)

    def save():
        report["whole_process_elapsed_ns"] = perf_counter_ns() - start
        report["peak_process_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024
        temporary = args.output.with_suffix(args.output.suffix + ".tmp")
        temporary.write_text(json.dumps(report, indent=2) + "\n")
        temporary.replace(args.output)

    for index, target in enumerate(targets):
        n = int(target["N"])
        tick = perf_counter_ns()
        result = factor_integer(n, options=options)
        report["results"].append({**target, "wall_ns": perf_counter_ns() - tick,
                                  "result": result})
        pair = result.get("factors")
        if pair is not None:
            if (len(pair) != 2 or any(type(x) is not int for x in pair)
                    or not 1 < pair[0] <= pair[1] < n
                    or n % pair[0] or pair[0] * pair[1] != n
                    or result.get("status") != "factored"):
                raise ArithmeticError("invalid proper-factor witness")
            report.update(status="factored", success={**target,
                          "factors": [str(x) for x in pair], "method": result["method"]})
            save()
            print("FACTOR_FOUND " + json.dumps(report["success"]), flush=True)
            return
        save()
        print(json.dumps({"target": target["label"], "status": result["status"],
                          "completed": index + 1, "of": len(targets)}), flush=True)
    report["source_unchanged_during_run"] = source_hashes() == before
    report["status"] = ("no_factor_within_declared_work" if report["source_unchanged_during_run"]
                        else "source_changed_during_run")
    save()
    if not report["source_unchanged_during_run"]:
        raise RuntimeError("source changed during the run; rerun this edition")
    print("RUN_COMPLETE " + json.dumps({"targets": len(targets),
                                        "seconds": report["whole_process_elapsed_ns"] / 1e9}), flush=True)


if __name__ == "__main__":
    main()
