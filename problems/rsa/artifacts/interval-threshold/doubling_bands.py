"""Input-only doubling-band comparison for small synthetic odd semiprimes."""
from __future__ import annotations

import argparse
import json
from math import isqrt
from pathlib import Path

from benchmark import OperationCounts, blocks, next_prime, timed


def adaptive(n: int, counts: OperationCounts | None = None) -> tuple[int, list[int]]:
    limit = isqrt(n)
    low, width = 2, 1
    bands = []
    while low <= limit:
        high = min(low + width - 1, limit)
        bands.append(high - low + 1)
        _, candidate = blocks(n, low | 1, high, stride=2, counts=counts)
        if candidate > 1:
            return candidate, bands
        low, width = high + 1, width * 2
    return 1, bands


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    rows = []
    for least_bound in (31, 127, 1021, 4093, 32749, 150000):
        q = next_prime(least_bound)
        p = next_prime(600_000_000_000 // q)
        n = q * p
        adaptive_stats = OperationCounts()
        full_stats = OperationCounts()
        adaptive_answer, bands = adaptive(n, adaptive_stats)
        _, full_answer = blocks(n, 3, isqrt(n), stride=2, counts=full_stats)
        assert adaptive_answer == full_answer == q
        assert sum(bands) < 2 * q
        rows.append({
            "bits": n.bit_length(), "q": q, "bands": bands, "total_width": sum(bands),
            "full_width": isqrt(n) - 1,
            "adaptive_modular_products": adaptive_stats.modular_products,
            "full_modular_products": full_stats.modular_products,
            "adaptive_packed_products": adaptive_stats.packed_integer_products,
            "full_packed_products": full_stats.packed_integer_products,
            "adaptive_us": timed(5, lambda: adaptive(n)),
            "full_us": timed(5, lambda: blocks(n, 3, isqrt(n), stride=2)),
        })
    report = json.dumps(rows, indent=2)
    if args.output is None:
        print(report)
    else:
        args.output.write_text(report + "\n")


if __name__ == "__main__":
    main()
