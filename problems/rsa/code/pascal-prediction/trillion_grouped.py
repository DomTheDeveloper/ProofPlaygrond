"""Replay the second trillion-midpoint calculation. Requires NumPy; the
independent trillion_midpoints.py uses only the Python standard library."""
import json
from math import isqrt, prod
from pathlib import Path
import numpy as np

from rsa280 import N
from trillion_midpoints import WIDTH, residue_classes

GROUPS = ((64, 27, 5, 7, 11, 13, 17, 19), (23, 29, 31, 37), (41, 43, 47),
          (53, 59, 61), (67, 71, 73), (79, 83, 89), (97, 101, 103),
          (107, 109, 113), (127, 131, 137), (139, 149, 151), (157, 163))


def calculate():
    start = isqrt(N) + 1
    classes = np.array([0], dtype=np.int64)
    period = 1
    for modulus in GROUPS[0]:
        allowed = residue_classes(start, modulus)
        possible = np.concatenate([classes + period*j for j in range(modulus)])
        ok = np.zeros(modulus, dtype=bool)
        ok[list(allowed)] = True
        classes = possible[ok[possible % modulus]]
        period *= modulus
    filters = []
    for group in GROUPS[1:]:
        size = prod(group)
        table = np.ones(size, dtype=bool)
        for modulus in group:
            for r in set(range(modulus)) - residue_classes(start, modulus):
                table[r::modulus] = False
        filters.append(table)
    totals = [0] * len(GROUPS)
    final = []
    for block in range(0, WIDTH, period):
        candidates = classes[classes < WIDTH - block] + block
        totals[0] += len(candidates)
        for i, table in enumerate(filters, 1):
            candidates = candidates[table[candidates % len(table)]]
            totals[i] += len(candidates)
        final.extend(map(int, candidates))
    hits = []
    for offset in final:
        square = (start + offset)**2 - N
        if isqrt(square)**2 == square:
            hits.append(offset)
    next_odd = (start + WIDTH) | 1
    gap = 2 * (isqrt(next_odd**2 - N - 1) + 1)
    return {"start": str(start), "width": WIDTH, "wheel_period": period,
            "wheel_classes": len(classes),
            "groups": [{"moduli": list(g), "survivors": n} for g, n in zip(GROUPS, totals)],
            "surviving_offsets": sorted(final), "square_hits": hits,
            "first_untested_odd": str(next_odd), "gap_lower_bound": str(gap),
            "gap_bits": gap.bit_length()}


if __name__ == "__main__":
    witness = Path(__file__).resolve().parents[2] / "witness/pascal-prediction/trillion-groups.json"
    if calculate() != json.loads(witness.read_text()):
        raise SystemExit("grouped midpoint result differs from the witness")
    print(f"Both group counts and the endpoint certificate match for {WIDTH:,} midpoints.")
