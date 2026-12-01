#!/usr/bin/env python3
"""Remove provably redundant prime-power lifts before split-CRT preparation.

The accepted set of integers is unchanged. This module preserves engine.py and
its archived benchmark hashes. All timing inputs and phase costs are recorded.
"""
from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
from datetime import datetime, timezone
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path
import random
import resource
import statistics
from time import perf_counter_ns
import tracemalloc

from engine import SharedIndex, SplitCRT, decode_sum, retained_bytes
from benchmark import environment, make_inputs, digest, prime

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUTPUT = HERE.parent.parent / "artifacts" / "residue-lifts"
PROFILES = {
    "odd_lifts": ((2, 2), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1)),
    "binary_and_odd_lifts": ((2, 10), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1)),
}
WIDTHS = (4096, 65536, 1048576)


def effective_exponent(n: int, p: int, exponent: int) -> tuple[int, str]:
    """Contract: p prime, exponent>=1, p does not divide positive N."""
    if p == 2:
        if exponent >= 3 and n % 8 in (3, 7):
            return 3, "binary_nonsquare_3_or_7_mod_8"
        if exponent >= 5 and n % 8 == 5:
            return 5, "binary_nonsquare_5_mod_8"
        return exponent, "retained"
    if exponent > 1 and pow(n % p, (p - 1) // 2, p) == p - 1:
        return 1, "odd_quadratic_nonresidue"
    return exponent, "retained"


@dataclass(frozen=True, slots=True)
class AdaptiveIndex:
    powers: tuple[tuple[int, int], ...]
    full: SharedIndex
    alternatives: dict[int, SharedIndex]

    @classmethod
    def build(cls, powers: tuple[tuple[int, int], ...]) -> "AdaptiveIndex":
        if not powers or any(e < 1 or not prime(p) for p, e in powers):
            raise ValueError("Declare positive powers of primes")
        if len({p for p, _ in powers}) != len(powers):
            raise ValueError("Prime bases must be distinct")
        full = SharedIndex.build(tuple(p ** e for p, e in powers))
        extras = set()
        for p, e in powers:
            if p != 2 and e > 1:
                extras.add(p)
            if p == 2 and e > 3:
                extras.add(8)
            if p == 2 and e > 5:
                extras.add(32)
        extras.difference_update(full.moduli)
        alternatives = {m: SharedIndex.build((m,)) for m in sorted(extras)}
        return cls(tuple(powers), full, alternatives)

    def prepare(self, n: int) -> "AdaptivePrepared":
        if n < 1 or gcd(n, self.full.period) != 1:
            raise ValueError("N must be positive and coprime to the declared period")
        effective, squares, inverses, decisions = [], [], [], []
        for i, (p, exponent) in enumerate(self.powers):
            reduced, reason = effective_exponent(n, p, exponent)
            m = p ** reduced
            effective.append(m)
            if reduced == exponent:
                squares.append(self.full.squares[i])
                inverses.append(self.full.even_inverses[i])
            else:
                source = self.alternatives[m]
                squares.append(source.squares[0])
                inverses.append(source.even_inverses[0])
            decisions.append((p, exponent, reduced, reason))
        selected = SharedIndex(tuple(effective), tuple(squares), tuple(inverses))
        prepared = SplitCRT.prepare(selected.prepare(n))
        return AdaptivePrepared(prepared, self.full.moduli, tuple(effective), tuple(decisions))

    def raw_payload_bytes(self) -> int:
        return self.full.raw_payload_bytes() + sum(x.raw_payload_bytes() for x in self.alternatives.values())


@dataclass(frozen=True, slots=True)
class AdaptivePrepared:
    crt: SplitCRT
    original_moduli: tuple[int, ...]
    effective_moduli: tuple[int, ...]
    decisions: tuple[tuple[int, int, int, str], ...]

    def candidates(self, low: int, high: int):
        return self.crt.candidates(low, high)


def hashes():
    return {name: sha256((HERE / name).read_bytes()).hexdigest()
            for name in ("engine.py", "benchmark.py", "adaptive_benchmark.py")}


def elapsed(tick):
    return (perf_counter_ns() - tick) / 1e9


def audit(output):
    tick = perf_counter_ns()
    component_cases, reduced_cases, positions = 0, 0, 0
    examples = []
    for p, exponents in ((2, range(1, 11)), (3, range(1, 5)), (5, range(1, 5)),
                         (7, range(1, 4)), (11, range(1, 3))):
        for exponent in exponents:
            index = AdaptiveIndex.build(((p, exponent),))
            m = p ** exponent
            for n in range(1, m):
                if n % p == 0:
                    continue
                exact = index.full.prepare(n)
                adaptive = index.prepare(n)
                effective = adaptive.crt.rows
                assert all(exact.flags[0][s] == effective.flags[0][s % effective.moduli[0]] for s in range(m))
                component_cases += 1
                positions += m
                if m != effective.moduli[0]:
                    reduced_cases += 1
            if exponent >= 3:
                n = next(x for x in range(1, m) if x % p and effective_exponent(x, p, exponent)[0] < exponent) if p != 2 or exponent >= 4 else 1
                adaptive = index.prepare(n)
                examples.append({"N": n, "p": p, "declared_exponent": exponent,
                                 "effective_modulus": adaptive.effective_moduli[0]})
    rng = random.Random(202612010072)
    interval_cases = 0
    for powers in (PROFILES["odd_lifts"], ((2, 8), (3, 2), (5, 2)), ((2, 6), (3, 3), (7, 2))):
        shared = AdaptiveIndex.build(powers)
        for _ in range(12):
            n = rng.getrandbits(128) | 1
            while gcd(n, shared.full.period) != 1:
                n += 2
            full = SplitCRT.prepare(shared.full.prepare(n))
            adaptive = shared.prepare(n)
            reduced_period = adaptive.crt.rows.period
            windows = [(0, 0), (reduced_period - 3, reduced_period + 21),
                       (0, min(3 * reduced_period + 17, 20000)),
                       ((1 << 64) + 13, (1 << 64) + 4096)]
            for low, high in windows:
                expected = list(full.candidates(low, high))
                assert list(adaptive.candidates(low, high)) == expected
                assert all(shared.full.prepare(n).accepts(s) for s in expected)
                interval_cases += 1
    result = {"all_assertions_passed": True, "component_cases": component_cases,
              "reduced_component_cases": reduced_cases, "complete_residue_positions": positions,
              "complete_interval_cases": interval_cases, "examples": examples,
              "source_sha256": hashes(), "elapsed_seconds": elapsed(tick),
              "claim": "Exact same accepted integer set; finite audit supplements the written no-gain and stabilization proofs."}
    (output / "adaptive_checks.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def inputs():
    challenge_specs = (
        ("RSA-280", "problems/rsa/witness/pascal-prediction/rsa280.json", "N",
         "https://mysterytwister.org/media/challenges/pdf/mtc3-rsa-11-en.pdf"),
        ("RSA-2048", "problems/rsa/artifacts/tooth-midpoint/midpoint.json", "modulus",
         "https://dev.mysterytwister.org/media/challenges/pdf/mtc3-rsa-38-en.pdf"),
    )
    results = []
    for label, path, key, source in challenge_specs:
        n = int(json.loads((ROOT / path).read_text())[key])
        root = isqrt(4 * n)
        results.append({"id": label, "N": n, "bits": n.bit_length(),
                        "low": root + (root * root < 4 * n), "input_path": path,
                        "source_url": source, "kind": "public_challenge",
                        "input_sha256": sha256(str(n).encode()).hexdigest()})
    results.extend({**item, "kind": "coprime_odd_kernel_input"} for item in make_inputs())
    for item in results:
        item["N_mod_8"] = item["N"] % 8
        item["characters_3_5_7"] = {str(p): 1 if pow(item["N"] % p, (p - 1) // 2, p) == 1 else -1 for p in (3, 5, 7)}
    return results


def run(output, rounds):
    started = perf_counter_ns()
    env = environment()
    checks = audit(output)
    cohort = inputs()
    trials, memory, builds = [], [], []
    references = {}
    for profile, powers in PROFILES.items():
        for item in cohort:
            shared = SharedIndex.build(tuple(p ** e for p, e in powers))
            full = SplitCRT.prepare(shared.prepare(item["N"]))
            for width in WIDTHS:
                high = item["low"] + width - 1
                values = list(full.candidates(item["low"], high))
                references[profile, item["id"], width] = (values, digest(values, (high.bit_length() + 7) // 8))
        for round_id in range(rounds):
            tick = perf_counter_ns()
            baseline = SharedIndex.build(tuple(p ** e for p, e in powers))
            baseline_build = elapsed(tick)
            tick = perf_counter_ns()
            adaptive_shared = AdaptiveIndex.build(powers)
            adaptive_build = elapsed(tick)
            builds.append({"profile": profile, "round": round_id,
                           "baseline_build_seconds": baseline_build,
                           "adaptive_build_seconds": adaptive_build,
                           "baseline_raw_shared_bytes": baseline.raw_payload_bytes(),
                           "adaptive_raw_shared_bytes": adaptive_shared.raw_payload_bytes()})
            for i, item in enumerate(cohort):
                order = ("baseline", "adaptive") if (i + round_id) % 2 == 0 else ("adaptive", "baseline")
                for method in order:
                    tick = perf_counter_ns()
                    if method == "baseline":
                        shared = baseline
                        prepared = SplitCRT.prepare(shared.prepare(item["N"]))
                        core, decisions = prepared, []
                        build = baseline_build
                    else:
                        shared = adaptive_shared
                        prepared = shared.prepare(item["N"])
                        core, decisions = prepared.crt, prepared.decisions
                        build = adaptive_build
                    setup = elapsed(tick)
                    for width in WIDTHS:
                        high = item["low"] + width - 1
                        tick = perf_counter_ns()
                        values = list(prepared.candidates(item["low"], high))
                        online = elapsed(tick)
                        expected, expected_hash = references[profile, item["id"], width]
                        assert values == expected
                        tick = perf_counter_ns()
                        witnesses = [fac for s in values if (fac := decode_sum(item["N"], s)) is not None]
                        verify = elapsed(tick)
                        trials.append({"profile": profile, "round": round_id, "input_id": item["id"],
                                       "kind": item["kind"], "bits": item["bits"], "width": width,
                                       "method": method, "T_build_seconds": build, "T_setup_seconds": setup,
                                       "T_online_seconds": online, "T_verify_seconds": verify,
                                       "candidates": len(values), "candidate_sha256": expected_hash,
                                       "effective_moduli": core.rows.moduli, "effective_period": core.rows.period,
                                       "A": len(core.alpha), "B": len(core.beta),
                                       "full_period_residue_count": core.rows.full_residue_count,
                                       "S_index_retained_python_bytes": retained_bytes((shared, prepared)),
                                       "period_pieces": high // core.rows.period - item["low"] // core.rows.period + 1,
                                       "decisions": decisions, "verified_factor_pairs": witnesses})
            print(f"{profile}: round {round_id + 1}/{rounds} complete", flush=True)

        # Four memory samples per profile: each challenge, each method.
        for item in cohort[:2]:
            for method in ("baseline", "adaptive"):
                tracemalloc.start()
                if method == "baseline":
                    shared = SharedIndex.build(tuple(p ** e for p, e in powers))
                    prepared = SplitCRT.prepare(shared.prepare(item["N"]))
                else:
                    shared = AdaptiveIndex.build(powers)
                    prepared = shared.prepare(item["N"])
                values = list(prepared.candidates(item["low"], item["low"] + max(WIDTHS) - 1))
                current, peak = tracemalloc.get_traced_memory()
                tracemalloc.stop()
                assert values == references[profile, item["id"], max(WIDTHS)][0]
                memory.append({"profile": profile, "input_id": item["id"], "method": method,
                               "width": max(WIDTHS), "incremental_current_bytes": current,
                               "S_peak_traced_python_bytes": peak,
                               "scope": "Fresh shared build, setup, complete output allocation; excludes interpreter and preexisting reference list."})
    summaries = []
    for profile in PROFILES:
        for item in cohort:
            for width in WIDTHS:
                for method in ("baseline", "adaptive"):
                    records = [r for r in trials if r["profile"] == profile and r["input_id"] == item["id"]
                               and r["width"] == width and r["method"] == method]
                    summary = {key: records[0][key] for key in ("profile", "input_id", "bits", "width", "method",
                               "candidates", "effective_moduli", "effective_period", "A", "B", "full_period_residue_count",
                               "S_index_retained_python_bytes", "period_pieces", "decisions")}
                    for key in ("T_build_seconds", "T_setup_seconds", "T_online_seconds", "T_verify_seconds"):
                        summary["median_" + key] = statistics.median(r[key] for r in records)
                    summary["median_first_query_seconds"] = statistics.median(sum(r[key] for key in
                        ("T_build_seconds", "T_setup_seconds", "T_online_seconds", "T_verify_seconds")) for r in records)
                    summaries.append(summary)
    amortized = []
    for profile in PROFILES:
        for method in ("baseline", "adaptive"):
            totals = []
            for repetition in range(rounds):
                local = [r for r in trials if r["profile"] == profile and r["method"] == method and r["round"] == repetition]
                total = local[0]["T_build_seconds"]
                for item in cohort:
                    group = [r for r in local if r["input_id"] == item["id"]]
                    total += group[0]["T_setup_seconds"] + sum(r["T_online_seconds"] + r["T_verify_seconds"] for r in group)
                totals.append(total)
            amortized.append({"profile": profile, "method": method, "Q_distinct_inputs": len(cohort),
                              "windows_per_input": len(WIDTHS), "total_seconds_each_round": totals,
                              "median_per_input_seconds": statistics.median(totals) / len(cohort)})
    result = {"generated_utc": datetime.now(timezone.utc).isoformat(), "source_sha256": hashes(),
              "environment": env, "rounds": rounds, "profiles": PROFILES, "widths": WIDTHS,
              "inputs": cohort, "shared_builds": builds, "summaries": summaries, "trials": trials,
              "complete_timed_queries": len(trials), "all_ordered_output_comparisons_passed": True,
              "allocation_samples": memory, "amortization": amortized,
              "whole_process_peak_RSS_bytes": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024,
              "total_elapsed_seconds": elapsed(started), "checks": checks,
              "scope": "Exact same local integer predicate before and after adaptive collapse. Complete declared windows, not the entire RSA sum interval. Every reported factor is exactly verified. No RSA challenge factorization claim."}
    (output / "adaptive_results.json").write_text(json.dumps(result, indent=2) + "\n")
    fields = ("profile", "input_id", "bits", "width", "method", "candidates", "effective_period", "A", "B",
              "median_T_build_seconds", "median_T_setup_seconds", "median_T_online_seconds", "median_T_verify_seconds",
              "median_first_query_seconds", "S_index_retained_python_bytes")
    with (output / "adaptive_summary.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fields, extrasaction="ignore", lineterminator="\n")
        writer.writeheader()
        writer.writerows(summaries)
    return {"queries": len(trials), "elapsed_seconds": result["total_elapsed_seconds"],
            "all_comparisons_passed": True, "checks": {key: checks[key] for key in
             ("component_cases", "reduced_component_cases", "complete_residue_positions", "complete_interval_cases")}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--checks-only", action="store_true")
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("rounds must be positive")
    args.output.mkdir(parents=True, exist_ok=True)
    if args.checks_only:
        result = audit(args.output)
    else:
        result = run(args.output, args.rounds)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
