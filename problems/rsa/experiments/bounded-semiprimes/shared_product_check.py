#!/usr/bin/env python3
"""Fixed-batch shared-product component audit; no coordinate or factor recovery.

The only dataset read is the pinned public inputs.json beside this source.
Every input is exactly 20 bits. Four supplied coefficient rows are tested at
the same 64 supplied-formula coordinates. Full Boolean arrays are compared,
including False entries, while counters are incremented at operation sites.

These are exact counts for this finite component workload, not bit-operation
counts, elapsed-time measurements, or a claim about recovery performance.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, fields
import hashlib
import json
from math import isqrt
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
INPUT_PATH = HERE / "inputs.json"
OUTPUT_PATH = HERE / "component_receipt.json"
EXPECTED_INPUT_SHA256 = "a43fa70659d41beabb87e3e06a9a833b7c14b79ff24042745c39d86b4be07ece"
INPUT_COUNT = 100
BIT_LENGTH = 20
COORDINATE_COUNT = 64
ROWS = ((1, 12), (3, 4), (4, 3), (12, 1))
COMMON_PRODUCT = 12
MISSING = object()


@dataclass
class Counters:
    discriminant_constructions: int = 0
    square_predicate_calls: int = 0
    negative_discriminant_rejections: int = 0
    isqrt_calls: int = 0
    root_square_verifications: int = 0
    cache_initializations: int = 0
    cache_key_constructions: int = 0
    cache_lookups: int = 0
    cache_misses: int = 0
    cache_hits: int = 0
    cache_stores: int = 0
    peak_cache_entries: int = 0
    output_row_allocations: int = 0
    output_entries_written: int = 0

    def include(self, other: Counters) -> None:
        """Sum event counts; retain the maximum sequential cache occupancy."""
        for field in fields(self):
            name = field.name
            if name == "peak_cache_entries":
                self.peak_cache_entries = max(self.peak_cache_entries, other.peak_cache_entries)
            else:
                setattr(self, name, getattr(self, name) + getattr(other, name))


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def load_public_inputs() -> tuple[list[dict], str]:
    data = INPUT_PATH.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    require(digest == EXPECTED_INPUT_SHA256, "The fixed public input batch has changed.")
    document = json.loads(data)
    cases = document["cases"]
    require(type(cases) is list and len(cases) == INPUT_COUNT, "Expected exactly 100 public cases.")
    for position, case in enumerate(cases, start=1):
        require(type(case) is dict and set(case) == {"case_id", "N"}, "Unexpected public case schema.")
        require(case["case_id"] == f"case-{position:03d}", "Unexpected fixed case ordering.")
        value = case["N"]
        require(type(value) is int and (1 << 19) <= value < (1 << 20), "Expected a 20-bit public N.")
    return cases, digest


def prepare_coordinates(value: int) -> tuple[list[int], dict[str, int]]:
    require((1 << 19) <= value < (1 << 20), "Component inputs must remain exactly 20 bits.")
    setup = {
        "multiplier_argument_constructions": 0,
        "ceil_sqrt_isqrt_calls": 0,
        "ceil_sqrt_square_checks": 0,
        "ceiling_increments": 0,
        "base_coordinate_constructions": 0,
        "coordinate_constructions": 0,
        "coordinate_container_allocations": 0,
    }
    setup["multiplier_argument_constructions"] += 1
    argument = COMMON_PRODUCT * value
    setup["ceil_sqrt_isqrt_calls"] += 1
    floor_root = isqrt(argument)
    setup["ceil_sqrt_square_checks"] += 1
    ceiling = floor_root
    if floor_root * floor_root < argument:
        setup["ceiling_increments"] += 1
        ceiling += 1
    setup["base_coordinate_constructions"] += 1
    base = 2 * ceiling
    setup["coordinate_container_allocations"] += 1
    coordinates = []
    for j in range(COORDINATE_COUNT):
        setup["coordinate_constructions"] += 1
        coordinates.append(base + 2 * j)
    require(len(coordinates) == COORDINATE_COUNT, "Coordinate construction length mismatch.")
    require(len(set(coordinates)) == COORDINATE_COUNT, "The common coordinates must be distinct.")
    return coordinates, setup


def exact_square(discriminant: int, counters: Counters) -> bool:
    counters.square_predicate_calls += 1
    if discriminant < 0:
        counters.negative_discriminant_rejections += 1
        return False
    counters.isqrt_calls += 1
    root = isqrt(discriminant)
    counters.root_square_verifications += 1
    return root * root == discriminant


def naive_rows(value: int, coordinates: list[int]) -> tuple[list[list[bool]], Counters]:
    """Evaluate every row/coordinate entry using the expanded coefficients."""
    require((1 << 19) <= value < (1 << 20), "Component inputs must remain exactly 20 bits.")
    counters = Counters()
    output = []
    for a, b in ROWS:
        counters.output_row_allocations += 1
        row = []
        for coordinate in coordinates:
            counters.discriminant_constructions += 1
            discriminant = coordinate * coordinate - 4 * a * b * value
            accepted = exact_square(discriminant, counters)
            counters.output_entries_written += 1
            row.append(accepted)
        output.append(row)
    return output, counters


def cached_rows(value: int, coordinates: list[int], row_products: tuple[int, ...]) -> tuple[list[list[bool]], Counters]:
    """A fresh cache per N; each key is (coefficient product, common coordinate)."""
    require((1 << 19) <= value < (1 << 20), "Component inputs must remain exactly 20 bits.")
    counters = Counters(cache_initializations=1)
    cache = {}
    output = []
    for product in row_products:
        counters.output_row_allocations += 1
        row = []
        for coordinate in coordinates:
            counters.cache_key_constructions += 1
            key = (product, coordinate)
            counters.cache_lookups += 1
            accepted = cache.get(key, MISSING)
            if accepted is MISSING:
                counters.cache_misses += 1
                counters.discriminant_constructions += 1
                discriminant = coordinate ** 2 - 4 * product * value
                accepted = exact_square(discriminant, counters)
                counters.cache_stores += 1
                cache[key] = accepted
                counters.peak_cache_entries = max(counters.peak_cache_entries, len(cache))
            else:
                counters.cache_hits += 1
            # A False cache value is retained as a hit and reconstructed too.
            counters.output_entries_written += 1
            row.append(accepted)
        output.append(row)
    return output, counters


def row_bytes(values: list[list[bool]]) -> bytes:
    return bytes(value for row in values for value in row)


def negative_control() -> dict:
    """Two fixed row pullbacks disagree although their free-coordinate polynomials coincide."""
    value, p, q = 15, 2, 7
    rows = ((3, 4), (4, 3))
    counter = Counters()
    entries = []
    for a, b in rows:
        coordinate = a * q + b * p
        counter.discriminant_constructions += 1
        discriminant = coordinate * coordinate - 4 * a * b * value
        accepted = exact_square(discriminant, counter)
        entries.append({"row": [a, b], "product": a * b, "weighted_coordinate": coordinate,
                        "discriminant": discriminant, "pullback_accepts": accepted})
    require(value < (1 << 20), "Negative control exceeded the bounded scope.")
    require(entries[0]["product"] == entries[1]["product"] == 12, "Control products differ.")
    require([entry["weighted_coordinate"] for entry in entries] == [29, 34], "Unexpected control coordinates.")
    require([entry["discriminant"] for entry in entries] == [121, 436], "Unexpected control discriminants.")
    require([entry["pullback_accepts"] for entry in entries] == [True, False], "Control did not separate the pullbacks.")
    return {
        "status": "passed_expected_inequality",
        "N": value,
        "supplied_candidate_pair": [p, q],
        "candidate_product": p * q,
        "entries": entries,
        "state": "A supplied candidate, not a solution of p*q=N.",
        "interpretation": "Equal a*b shares the discriminant test at one common coordinate; it does not equate row-dependent weighted coordinates or their pullback memberships.",
        "counter_scope": "Separate control only; not included in the 100-case comparison counters.",
        "counters": asdict(counter),
    }


def main() -> None:
    require(len(sys.argv) == 1, "This audit accepts no arguments or alternative input batches.")
    cases, input_hash = load_public_inputs()
    row_products_list = []
    row_product_constructions = 0
    for a, b in ROWS:
        row_product_constructions += 1
        row_products_list.append(a * b)
    row_products = tuple(row_products_list)
    require(all(product == COMMON_PRODUCT for product in row_products), "Rows must share product 12.")

    naive_total, cached_total = Counters(), Counters()
    setup_total: dict[str, int] = {}
    naive_hash, cached_hash = hashlib.sha256(), hashlib.sha256()
    case_results = []
    equality_checks = 0
    for case in cases:
        value = case["N"]
        coordinates, setup = prepare_coordinates(value)
        for name, count in setup.items():
            setup_total[name] = setup_total.get(name, 0) + count
        naive, naive_counts = naive_rows(value, coordinates)
        cached, cached_counts = cached_rows(value, coordinates, row_products)
        require(len(naive) == len(cached) == len(ROWS), "Output row count mismatch.")
        for direct_row, shared_row in zip(naive, cached, strict=True):
            require(len(direct_row) == len(shared_row) == COORDINATE_COUNT, "Output width mismatch.")
            for direct, shared in zip(direct_row, shared_row, strict=True):
                equality_checks += 1
                require(type(direct) is bool and type(shared) is bool and direct == shared,
                        "The full Boolean outputs disagree.")
        require(all(row == naive[0] for row in naive), "Equal products differ at common coordinates.")
        require(naive_counts.discriminant_constructions == naive_counts.isqrt_calls == 256,
                "Unexpected direct evaluation counts.")
        require(cached_counts.discriminant_constructions == cached_counts.isqrt_calls == 64,
                "Unexpected shared evaluation counts.")
        require(cached_counts.cache_lookups == 256 and cached_counts.cache_misses == 64 and
                cached_counts.cache_hits == 192 and cached_counts.cache_stores == 64 and
                cached_counts.peak_cache_entries == 64, "Unexpected cache event counts.")
        require(naive_counts.negative_discriminant_rejections == cached_counts.negative_discriminant_rejections == 0,
                "The chosen common coordinates must give nonnegative discriminants.")
        naive_encoded, cached_encoded = row_bytes(naive), row_bytes(cached)
        naive_hash.update(naive_encoded)
        cached_hash.update(cached_encoded)
        case_results.append({
            "case_id": case["case_id"], "N": value, "coordinates": coordinates,
            "output_shape": [len(ROWS), COORDINATE_COUNT], "outputs_equal": True,
            "naive_output_sha256": hashlib.sha256(naive_encoded).hexdigest(),
            "cached_output_sha256": hashlib.sha256(cached_encoded).hexdigest(),
            "accepted_entries_per_row": [sum(row) for row in naive],
            "setup_counters": setup,
            "naive_counters": asdict(naive_counts), "cached_counters": asdict(cached_counts),
        })
        naive_total.include(naive_counts)
        cached_total.include(cached_counts)
        del naive, cached, naive_encoded, cached_encoded

    control = negative_control()
    require(equality_checks == INPUT_COUNT * len(ROWS) * COORDINATE_COUNT, "Incomplete array comparison.")
    require(naive_hash.hexdigest() == cached_hash.hexdigest(), "Output digests disagree.")
    receipt = {
        "schema_version": 1,
        "status": "passed",
        "scope": "Identity/component audit on one fixed public batch; no recovery driver, recovered factors, or recovery-speed claim.",
        "input_access": {"public_inputs_file": INPUT_PATH.name, "input_sha256": input_hash,
                         "case_count": len(cases), "exact_bit_length": BIT_LENGTH,
                         "minimum_N": min(case["N"] for case in cases),
                         "maximum_N": max(case["N"] for case in cases),
                         "labels_or_ground_truth_read": False},
        "configuration": {"rows": [list(row) for row in ROWS], "row_products": list(row_products),
                          "coordinates_per_case": COORDINATE_COUNT,
                          "coordinate_rule": "s_j = 2*ceil_sqrt(12*N) + 2*j, j=0,...,63",
                          "cache_key": ["coefficient_product", "common_coordinate"],
                          "cache_scope": "Fresh cache for each N; no cache is shared across inputs.",
                          "evaluation_schedule": "Every row/coordinate entry is materialized; no survivor short-circuiting."},
        "setup": {"row_product_constructions_once_for_batch": row_product_constructions,
                  "per_case_setup_totals": setup_total,
                  "setup_sharing": "The same supplied coordinate list is used by both comparison arms; its setup is reported separately."},
        "comparison": {"naive": asdict(naive_total), "cached": asdict(cached_total),
                       "boolean_entries_compared": equality_checks, "all_arrays_equal": True,
                       "discriminant_constructions_saved": naive_total.discriminant_constructions - cached_total.discriminant_constructions,
                       "isqrt_calls_saved": naive_total.isqrt_calls - cached_total.isqrt_calls},
        "output_hashes": {"format": "One byte 0x00/0x01 per Boolean, row-major within each case, cases in public input order.",
                          "naive_sha256": naive_hash.hexdigest(), "cached_sha256": cached_hash.hexdigest()},
        "counter_semantics": {
            "unit_model": "Named event counts at the indicated call or write sites; these are not total arithmetic-operation counts and are not added into a total running-time measure.",
            "discriminant_constructions": "Incremented when a complete integer discriminant expression is evaluated; not a count of its internal bit operations.",
            "isqrt_calls": "Actual math.isqrt invocations for nonnegative discriminants, excluding the separately counted coordinate-setup isqrt.",
            "cache_initializations": "One empty dictionary creation per input; no prefilled table is initialized. Enumeration writes are the separately counted cache_stores.",
            "cache_key_constructions": "One tuple (coefficient_product, common_coordinate) constructed per requested output; tuple hashing and equality internals are not counted.",
            "cache_lookups": "Actual dict.get calls; False is a cached result, not a miss.",
            "cache_stores": "Actual cache assignments on misses; all requested outputs are then reconstructed.",
            "output_entries_written": "One append for every requested Boolean entry, including repeated rows and False values; counted in both arms.",
            "peak_cache_entries": "Maximum simultaneously retained dictionary entries with per-input sequential caches; not total process memory.",
            "unmodeled_costs": ["Bit complexity of integer arithmetic and isqrt", "Tuple hashing and equality costs",
                                "Dictionary internals, allocation, and memory in bytes", "Input parsing and validation",
                                "Output hashing and receipt serialization", "Verification and comparison running time"],
            "timing": "No elapsed-time comparison is made, and these counters do not establish a speedup of a recovery algorithm.",
            "validation": "Checks use require(), which raises ValueError; no Python assert statements are used, so optimized execution does not disable validation.",
        },
        "negative_control": control,
        "cases": case_results,
        "source": {"script": Path(__file__).name,
                   "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   "python_version": sys.version.split()[0]},
    }
    OUTPUT_PATH.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "cases": len(cases),
                      "naive_discriminant_constructions": naive_total.discriminant_constructions,
                      "cached_discriminant_constructions": cached_total.discriminant_constructions,
                      "naive_isqrt_calls": naive_total.isqrt_calls, "cached_isqrt_calls": cached_total.isqrt_calls,
                      "cache_lookups": cached_total.cache_lookups, "cache_misses": cached_total.cache_misses,
                      "cache_hits": cached_total.cache_hits, "cache_stores": cached_total.cache_stores,
                      "peak_cache_entries": cached_total.peak_cache_entries,
                      "output_entries_compared": equality_checks, "output_sha256": naive_hash.hexdigest(),
                      "negative_control": control["status"], "receipt": OUTPUT_PATH.name}, indent=2))


if __name__ == "__main__":
    main()
