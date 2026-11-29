"""Verify 2^40 consecutive Fermat midpoints of the public RSA-280 integer.

Each 393- or 394-bit integer represents one CRT progression. Its jth bit denotes
the midpoint start + r + j*period. Removing a bit requires only a public modular
nonsquare. The standard library is sufficient.
"""
from array import array
import json
from math import isqrt
from pathlib import Path

from rsa280 import N

BASE = (19, 17, 13, 11, 7, 5, 27, 64)
TAIL = (23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163)
WIDTH = 1 << 40
WITNESS = Path(__file__).resolve().parents[2] / "witness/pascal-prediction/trillion-midpoints.json"


def residue_classes(start, modulus):
    squares = {x*x % modulus for x in range(modulus)}
    return {i for i in range(modulus) if ((start+i)**2-N) % modulus in squares}


def wheel(allowed):
    period = 1
    classes = array("I", [0])
    for modulus in BASE:
        inverse = pow(period, -1, modulus)
        # Each admitted residue class has exactly one extension for each new class.
        classes = array("I", (r + period * (((a-r) * inverse) % modulus)
                              for a in sorted(allowed[modulus]) for r in classes))
        period *= modulus
    return period, classes


def calculate():
    start = isqrt(N) + 1
    allowed = {m: residue_classes(start, m) for m in BASE + TAIL}
    period, classes = wheel(allowed)
    whole, remainder = divmod(WIDTH, period)
    full = whole + int(remainder != 0)
    long_mask, short_mask = (1 << full) - 1, (1 << whole) - 1
    masks = []
    for modulus in TAIL:
        table = []
        for r in range(modulus):
            table.append(sum(1 << j for j in range(full)
                             if (r + period*j) % modulus in allowed[modulus]))
        masks.append(table)
    emptied = [0] * len(TAIL)
    remaining = []
    for r in classes:
        alive = long_mask if r < remainder else short_mask
        for j, modulus in enumerate(TAIL):
            alive &= masks[j][r % modulus]
            if not alive:
                emptied[j] += 1
                break
        while alive:
            bit = alive & -alive
            remaining.append(r + period * (bit.bit_length() - 1))
            alive ^= bit
    counts = {"width": WIDTH, "wheel": period, "classes": len(classes),
              "progression_lengths": [whole, full], "tail_width": remainder,
              "zero_at": [{"modulus": m, "classes_emptied": v} for m, v in zip(TAIL, emptied)],
              "remaining": sorted(remaining)}
    next_odd = (start+WIDTH) | 1
    gap = 2 * (isqrt(next_odd**2-N-1) + 1)
    return {"N": str(N), "start": str(start), "last_midpoint": str(start+WIDTH-1),
            "first_untested_odd": str(next_odd), "factor_gap_lower_bound": str(gap),
            "gap_bits": gap.bit_length(), "progression_certificate": counts}


if __name__ == "__main__":
    actual = calculate()
    expected = json.loads(WITNESS.read_text())
    if actual != expected or actual["progression_certificate"]["remaining"]:
        raise SystemExit("trillion-midpoint certificate mismatch")
    print(f"Excluded {WIDTH:,} consecutive midpoints. Factor gap has at least {actual['gap_bits']} bits.")
