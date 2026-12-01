"""From-N QR-sieve wheel for Fermat-midpoint searches (the one filter screen_atlas
certified as worth timing).

A Fermat/midpoint search tests midpoints m for m^2 - N a perfect square. Only m with
m^2 - N a quadratic residue modulo each small prime can qualify (constant-floors paper
Section 5: the local-image constraint, computable from N). This module precomputes the
surviving residues modulo a wheel W = 2^4 * 3^2 * 5 * 7 * 11 * 13 = 720720 and skips the
expensive integer square-root test on the ~98% of midpoints that cannot be squares.

Honest scope (the paper's own): this is a from-N CANDIDATE-COUNT reduction, a large
constant factor on the number of square tests -- NOT a change to the exponential cost
of a balanced Fermat search, and no help at all against a search that already sieves
the same primes (e.g. missing_sum's sum sieve over 3..97). It reads only N.
"""
from __future__ import annotations

from math import isqrt
from time import perf_counter

WHEEL_MOD = 720720            # 2^4 * 3^2 * 5 * 7 * 11 * 13


def survivor_mask(N, mod=WHEEL_MOD):
    """bytearray of length `mod`: 1 at residues m (mod `mod`) with m^2-N a square mod
    `mod`, else 0. Depends only on N mod `mod`. ~O(mod)."""
    squares = bytearray(mod)
    for x in range(mod):
        squares[x * x % mod] = 1
    Nm = N % mod
    mask = bytearray(mod)
    for m in range(mod):
        if squares[(m * m - Nm) % mod]:
            mask[m] = 1
    return mask


def survivor_fraction(mask):
    return sum(mask) / len(mask)


def survivor_gaps(mask):
    """(survivor residues, gaps to the next survivor cycling through the period)."""
    mod = len(mask)
    res = [m for m in range(mod) if mask[m]]
    if not res:
        return [], []
    gaps = [res[(i + 1) % len(res)] - res[i] for i in range(len(res) - 1)]
    gaps.append(mod - res[-1] + res[0])          # wrap to the next period
    return res, gaps


def wheeled_fermat(N, max_candidates, *, mod=WHEEL_MOD, mask=None):
    """Fermat midpoint scan that STEPS DIRECTLY between wheel survivors (skipping the
    ~99.6% of midpoints that cannot be squares), so it does one square test per
    survivor over a window of up to max_candidates midpoints. Pure from N.
    Returns (factor_pair_or_None, stats)."""
    t0 = perf_counter()
    if mask is None:
        mask = survivor_mask(N, mod)
    res, gaps = survivor_gaps(mask)
    stats = {"method": "wheeled_fermat", "wheel_mod": mod,
             "survivor_fraction": round(survivor_fraction(mask), 5),
             "window": max_candidates, "square_tests": 0, "factor": None}
    if not res:
        stats["seconds"] = round(perf_counter() - t0, 4)
        return None, stats
    a0 = isqrt(N)
    a0 += a0 * a0 < N
    stop = a0 + max_candidates
    # align a to the first survivor residue >= a0
    r0 = a0 % mod
    import bisect
    j = bisect.bisect_left(res, r0)
    a = a0 + (res[j] - r0 if j < len(res) else mod - r0 + res[0])
    i = j % len(res)
    while a < stop:
        stats["square_tests"] += 1
        z = a * a - N
        d = isqrt(z)
        if d * d == z:
            p, q = a - d, a + d
            if 1 < p and p * q == N:
                stats["factor"] = (p, q)
                break
        a += gaps[i]
        i = (i + 1) % len(res)
    stats["seconds"] = round(perf_counter() - t0, 4)
    return stats["factor"], stats


def plain_fermat(N, max_candidates):
    """The unfiltered scan, for comparison: a square test on every midpoint."""
    t0 = perf_counter()
    a = isqrt(N)
    a += a * a < N
    stats = {"method": "plain_fermat", "candidates": 0, "square_tests": 0, "factor": None}
    for _ in range(max_candidates):
        stats["candidates"] += 1
        stats["square_tests"] += 1
        z = a * a - N
        d = isqrt(z)
        if d * d == z:
            p, q = a - d, a + d
            if 1 < p and p * q == N:
                stats["factor"] = (p, q)
                break
        a += 1
    stats["seconds"] = round(perf_counter() - t0, 4)
    return stats["factor"], stats


if __name__ == "__main__":
    import argparse
    import json
    import random
    import sympy
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("-N", type=int, default=None)
    ap.add_argument("--window", type=int, default=3_000_000)
    args = ap.parse_args()
    N = args.N
    if N is None:
        rng = random.Random(1)
        p = int(sympy.nextprime(rng.randrange(1 << 59, 1 << 60)))
        q = int(sympy.nextprime(rng.randrange(1 << 59, 1 << 60)))
        N = p * q
    mask = survivor_mask(N)
    fw = wheeled_fermat(N, args.window, mask=mask)[1]
    pf = plain_fermat(N, args.window)[1]
    print(json.dumps({"N_bits": N.bit_length(), "window": args.window,
                      "wheeled": fw, "plain": pf,
                      "square_test_reduction": round(pf["square_tests"] / max(1, fw["square_tests"]), 1),
                      "wallclock_speedup": round(pf["seconds"] / max(1e-9, fw["seconds"]), 2)},
                     indent=1))
