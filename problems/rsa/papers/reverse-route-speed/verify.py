#!/usr/bin/env python3
"""Recompute the historical bounded-recovery timing evidence; run no solvers.

By Dom the Developer. This audit reads the pinned receipt and compressed raw
records, checks their integrity, and recomputes the published statistics.
It performs no factor search and records no new runtime measurements.
Run from any directory. Use --output PATH to save the deterministic report.
"""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import statistics
import sys


SOURCE_COMMIT = "8eb63422697f463ee6c6bc84f14cac7b2a7d7da3"
BENCHMARK_DIR = (
    Path(__file__).resolve().parents[2]
    / "artifacts/reverse-route-speed/benchmark"
)
EXPECTED_HASHES = {
    "receipt": "f0f7208bef6787e531e2c69986b40ff91b372d75ae37dcdef6f29518339ccfd7",
    "compressed_raw": "7c4bf688b725c28e8b30d3b88b394e87cdea0902c9d7050ddc60b0c8453a1634",
    "uncompressed_raw": "840caca3532098752c6294290b4e3d4e086b02540dae558a55a08765de933218",
}
METHODS = (
    "boxes_original", "boxes_no_counters", "affine_rows", "trial_plain",
    "trial_refined", "fermat_parity", "fermat_wheel128",
)
COMPARISONS = (
    ("affine_rows", "boxes_no_counters"),
    ("affine_rows", "trial_refined"),
    ("fermat_wheel128", "fermat_parity"),
    ("fermat_wheel128", "trial_refined"),
)


class AuditError(ValueError):
    """A source, record, or recomputed statistic did not match."""


def require(condition, message):
    if not condition:
        raise AuditError(message)


def equal(actual, expected, label):
    require(actual == expected, f"{label}: {actual!r} != {expected!r}")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def comparison(cases, new, baseline):
    ratios = [r["median_ns"][baseline] / r["median_ns"][new] for r in cases]
    worst = min(cases, key=lambda r: r["median_ns"][baseline] / r["median_ns"][new])
    return {
        "new": new,
        "baseline": baseline,
        "cases": len(cases),
        "new_faster_case_medians": sum(v > 1 for v in ratios),
        "equal_case_medians": sum(v == 1 for v in ratios),
        "new_slower_case_medians": sum(v < 1 for v in ratios),
        "ratio_of_group_medians": (
            statistics.median(r["median_ns"][baseline] for r in cases)
            / statistics.median(r["median_ns"][new] for r in cases)
        ),
        "median_of_paired_ratios": statistics.median(ratios),
        "least_paired_ratio": min(ratios),
        "least_ratio_case": {
            "id": worst["id"], "N": worst["N"],
            "new_median_ns": worst["median_ns"][new],
            "baseline_median_ns": worst["median_ns"][baseline],
        },
    }


def audit(benchmark_dir=BENCHMARK_DIR):
    receipt_bytes = (benchmark_dir / "recovery-benchmark.json").read_bytes()
    compressed = (benchmark_dir / "recovery-benchmark-raw.jsonl.gz").read_bytes()
    equal(digest(receipt_bytes), EXPECTED_HASHES["receipt"], "receipt SHA-256")
    equal(digest(compressed), EXPECTED_HASHES["compressed_raw"], "compressed raw SHA-256")
    raw = gzip.decompress(compressed)
    equal(digest(raw), EXPECTED_HASHES["uncompressed_raw"], "uncompressed raw SHA-256")
    receipt = json.loads(receipt_bytes)
    equal(receipt["raw_sha256"], EXPECTED_HASHES["compressed_raw"], "receipt raw hash")
    equal(receipt["raw_uncompressed_sha256"], EXPECTED_HASHES["uncompressed_raw"], "receipt decoded hash")
    equal(receipt["repetitions"], 7, "repetition count")
    rows = [json.loads(line) for line in raw.splitlines()]
    equal(len(rows), 4342, "raw case count")
    equal(len(rows), receipt["timed_distinct_cases"], "receipt case count")
    equal(len({r["id"] for r in rows}), len(rows), "unique case IDs")
    equal(len({r["N"] for r in rows}), len(rows), "unique products")
    durations_checked = 0
    for row in rows:
        label = row["id"]
        require(row["role"] in ("control", "test"), f"{label}: unexpected role")
        require(type(row["N"]) is int and row["N"] > 0, f"{label}: invalid N")
        equal(row["N"].bit_length(), row["product_bits"], f"{label}: product width")
        p, q = row["factors"]
        require(type(p) is int and type(q) is int and p > q > 1, f"{label}: invalid factors")
        equal(p * q, row["N"], f"{label}: factor product")
        equal(p.bit_length(), row["factor_bits"], f"{label}: larger-factor width")
        equal(q.bit_length(), row["factor_bits"], f"{label}: smaller-factor width")
        equal(set(row["durations_ns"]), set(METHODS), f"{label}: duration methods")
        equal(set(row["median_ns"]), set(METHODS), f"{label}: median methods")
        for method in METHODS:
            values = row["durations_ns"][method]
            equal(len(values), 7, f"{label}/{method}: duration count")
            require(all(type(v) is int and v > 0 for v in values), f"{label}/{method}: invalid duration")
            equal(statistics.median(values), row["median_ns"][method], f"{label}/{method}: case median")
            durations_checked += len(values)
    equal(durations_checked, 212758, "total durations")
    equal(sum(r["role"] == "control" for r in rows), 4042, "control count")
    equal(sum(r["role"] == "test" for r in rows), 300, "held-out count")

    identities = []
    method_summaries = paired_summaries = work_summaries = 0
    held_out = []
    for group in receipt["groups"]:
        role = group["role"]
        field = "factor_bits" if role == "control" else "product_bits"
        width = group[field]
        identities.append((role, width))
        cases = [r for r in rows if r["role"] == role and r[field] == width]
        equal(len(cases), group["cases"], f"{role}/{width}: group count")
        require(bool(cases), f"{role}/{width}: empty group")
        if role == "control":
            equal(min(r["product_bits"] for r in cases), group["product_bits_min"], "control minimum width")
            equal(max(r["product_bits"] for r in cases), group["product_bits_max"], "control maximum width")
        equal(set(group["methods"]), set(METHODS), f"{role}/{width}: summary methods")
        for method in METHODS:
            values = sorted(r["median_ns"][method] for r in cases)
            expected = {
                "median_ns": statistics.median(values),
                "mean_ns": statistics.mean(values),
                "p95_case_median_ns": values[(95 * len(values) + 99) // 100 - 1],
                "worst_case_median_ns": max(values),
                "worst_single_call_ns": max(v for r in cases for v in r["durations_ns"][method]),
                "sum_case_median_ns": sum(values),
            }
            equal(group["methods"][method], expected, f"{role}/{width}/{method}: summary")
            method_summaries += 1
        for key, published in group["paired_speedup_medians"].items():
            new, baseline = key.split("_over_")
            actual = statistics.median(r["median_ns"][baseline] / r["median_ns"][new] for r in cases)
            equal(actual, published, f"{role}/{width}/{key}: paired ratio")
            paired_summaries += 1
        for method, totals in group["work_totals"].items():
            for field_name, published in totals.items():
                equal(sum(r["work"][method][field_name] for r in cases), published,
                      f"{role}/{width}/{method}/{field_name}: work total")
                work_summaries += 1
        if role == "test":
            held_out.append({
                "product_bits": width, "cases": len(cases),
                "methods": group["methods"],
                "comparisons": [comparison(cases, new, old) for new, old in COMPARISONS],
            })
    expected_groups = [("control", n) for n in range(3, 11)] + [("test", n) for n in (24, 28, 32)]
    equal(sorted(identities), sorted(expected_groups), "group identities")
    largest = max(rows, key=lambda r: r["N"])
    largest_record = {k: largest[k] for k in ("id", "N", "factors", "factor_bits", "product_bits")}
    equal(largest_record, receipt["largest_recovered"], "largest recovered record")
    return {
        "public_byline": "Dom the Developer",
        "source_commit": SOURCE_COMMIT,
        "scope": "Historical-record recomputation only: no solver execution and no new runtime measurements.",
        "source_directory": "problems/rsa/artifacts/reverse-route-speed/benchmark",
        "verified_sha256": EXPECTED_HASHES,
        "all_checks_passed": True,
        "verified_counts": {
            "timed_distinct_cases": len(rows), "recorded_durations": durations_checked,
            "method_group_summaries": method_summaries,
            "paired_ratio_summaries": paired_summaries, "work_totals": work_summaries,
            "affine_faster_than_boxes_case_medians": sum(
                r["median_ns"]["affine_rows"] < r["median_ns"]["boxes_no_counters"] for r in rows
            ),
        },
        "largest_timed_recovery": largest_record,
        "ratio_definition": "baseline/new time; a ratio above one favors the new method. Both times are per-case seven-call medians.",
        "held_out": held_out,
        "limitations": [
            "This audit checks the recorded products and statistics, not the historical execution of each call.",
            "The 75 training cases are absent from the raw timing record and are not reverified here.",
            "Recorded source-code hashes and dataset hashes are not independently checked against those files by this script.",
            "The raw record stores one returned factor tuple per case; the original runner asserts every timed return agrees with the expected pair.",
            "Measurements are warm-per-input observations from one recorded Python environment, not universal or asymptotic speed guarantees.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="save the deterministic JSON report to this path")
    args = parser.parse_args()
    try:
        report = json.dumps(audit(), indent=2, ensure_ascii=False) + "\n"
        if args.output:
            args.output.write_text(report, encoding="utf-8")
            print(f"Historical evidence audit passed; report: {args.output.resolve()}")
        else:
            print(report, end="")
    except (OSError, ValueError, TypeError, KeyError, IndexError) as exc:
        print(f"Historical evidence audit failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
