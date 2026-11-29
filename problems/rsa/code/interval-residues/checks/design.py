"""Build labeled quadratic hints without choosing by sorted-root orientation."""
from bisect import bisect_left
from math import gcd, isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
HEIGHT = 8191
BASES = [x for x in range(3, 400, 2) if all(x % d for d in range(3, isqrt(x) + 1, 2))][:64]
DAMAGE = tuple(range(5, 64, 8))


def aligned(p, q, ell, m):
    H = HEIGHT
    a, b = p * pow(4, -1, m) % m, q * pow(4, -1, m) % m
    radius = H // 4
    right = sorted((v * b % m, v) for v in range(1, H + 1, 2) if v % ell)
    for u in range(1, H + 1, 2):
        if u % ell == 0:
            continue
        center = u * a % m
        lo, hi = center - radius, center + radius
        ranges = ([(0, hi), (lo + m, m - 1)] if lo < 0 else
                  [(lo, m - 1), (0, hi - m)] if hi >= m else [(lo, hi)])
        for start, stop in ranges:
            j = bisect_left(right, (start, 0))
            while j < len(right) and right[j][0] <= stop:
                y, v = right[j]
                e = (center - y) % m
                if e * 2 > m:
                    e -= m
                e *= 4
                if (2 * u * p - e) % ell:
                    assert (u * p - v * q - e) % m == 0
                    return u, v, e
                j += 1
    return None


def change(row, N):
    ell, exponent, u, v, e = row
    for j in range(1, 2 * HEIGHT):
        diff = 4 * ((j + 1) // 2) * (1 if j % 2 else -1)
        if diff % ell == 0 or abs(e + diff) > HEIGHT:
            continue
        disc = ((e + diff) ** 2 + 4 * u * v * N) % ell
        if pow(disc, (ell - 1) // 2, ell) == 1:
            return [ell, exponent, u, v, e + diff]
    raise ValueError("failed to produce two simple unit roots")


def main():
    cases = json.loads((ROOT / "checks/example_labels.json").read_text())
    clean, altered = {}, {}
    for case in cases:
        key, p, q = str(case["label"]), int(case["p"]), int(case["q"])
        panel = []
        for ell in BASES:
            m, h = ell, 1
            while m * ell <= HEIGHT ** 3:
                m, h = m * ell, h + 1
            triple = aligned(p, q, ell, m)
            while triple is None:
                m, h = m // ell, h - 1
                assert h >= 1
                triple = aligned(p, q, ell, m)
            panel.append([ell, h, *triple])
        clean[key] = panel
        altered[key] = [change(row, p*q) if i in DAMAGE else row for i, row in enumerate(panel)]
        print(key, len(panel), "equations, differing rows", len(DAMAGE), flush=True)
    for name, records in [("checks/clean.json", clean), ("data/unsigned.json", altered)]:
        (ROOT / name).write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    main()
