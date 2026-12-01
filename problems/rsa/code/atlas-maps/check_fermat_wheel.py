#!/usr/bin/env python3
"""Checks for fermat_wheel.py (the from-N QR-sieve Fermat-midpoint wheel).

Correctness: the TRUE midpoint of any semiprime always survives the wheel (its
m^2-N is an exact square, hence a QR modulo everything), so the wheel never discards
a real factor; the wheeled scan finds the same factor as an unfiltered scan when the
midpoint is in window; the survivor fraction is small; and the heuristic screen rates
the wheel WORTH_TIMING vs an unfiltered scan but REDUNDANT vs a scan already using it.
"""
from __future__ import annotations

import random
from math import isqrt

import sympy

import fermat_wheel as fw
import heuristic_screen as hs

FAILS = []


def check(name, cond, extra=""):
    print(("PASS " if cond else "FAIL ") + name + ((" " + extra) if extra else ""))
    if not cond:
        FAILS.append(name)


def _P(rng, bits):
    return int(sympy.nextprime(rng.randrange(1 << (bits - 1), 1 << bits)))


def check_never_discards_true_midpoint():
    rng = random.Random(11)
    ok = True
    for _ in range(50):
        p, q = _P(rng, 40), _P(rng, 40)
        N = p * q
        if N % 2 == 0:
            continue
        m = (p + q) // 2                       # the true Fermat midpoint (p,q odd -> integer)
        mask = fw.survivor_mask(N)
        ok &= mask[m % fw.WHEEL_MOD] == 1      # m^2-N = ((p-q)/2)^2 is an exact square
    check("wheel never discards the true midpoint (50 semiprimes)", ok)


def check_finds_planted_factor():
    # a close pair whose midpoint is within the window: wheeled == plain, both correct
    ok = True
    rng = random.Random(3)
    for _ in range(6):
        p = _P(rng, 50)
        q = int(sympy.nextprime(p + rng.randrange(2, 4_000_000)))
        N = p * q
        fwf, _ = fw.wheeled_fermat(N, 5_000_000)
        pf, _ = fw.plain_fermat(N, 5_000_000)
        ok &= (fwf == pf) and (fwf in ((p, q), (q, p)))
    check("wheeled scan finds the same factor as an unfiltered scan", ok)


def check_reduction():
    rng = random.Random(1)
    N = _P(rng, 60) * _P(rng, 60)
    mask = fw.survivor_mask(N)
    frac = fw.survivor_fraction(mask)
    check("wheel survivor fraction is small (< 1%)", frac < 0.01, "frac=%.5f" % frac)
    _, a = fw.wheeled_fermat(N, 2_000_000, mask=mask)
    _, b = fw.plain_fermat(N, 2_000_000)
    red = b["square_tests"] / max(1, a["square_tests"])
    check("wheel gives >= 50x fewer square tests over a 2M window", red >= 50, "%.0fx" % red)


def check_screen_verdict():
    N = 1000003 * 1000033
    wheel = hs.fermat_survivors(N, 144)
    v, _ = hs.screen("wheel vs bare", from_N=True, proposal_survivors=wheel,
                     baseline_survivors=frozenset(range(144)))
    check("screen: wheel is WORTH_TIMING vs an unfiltered scan", v == hs.WORTH_TIMING)
    v, _ = hs.screen("wheel vs wheel", from_N=True, proposal_survivors=wheel, baseline_survivors=wheel)
    check("screen: wheel is REDUNDANT vs a scan already using it", v == hs.REDUNDANT)


def check_pipeline_stage():
    # the wheeled stage catches a moderate-gap pair that fermat_prefix misses
    from factor_portfolio import factor_integer, STRONG_OPTIONS
    p = int(sympy.nextprime(1 << 40))
    q = int(sympy.nextprime(p + (1 << 32)))     # midpoint ~2e6 above sqrt(N): beyond fermat_prefix
    N = p * q
    r = factor_integer(N, options=STRONG_OPTIONS)
    check("solve(x) strong pipeline factors via the wheeled stage",
          r["factors"] in ((p, q), (q, p)) and r["method"] == "wheeled_fermat")


if __name__ == "__main__":
    check_never_discards_true_midpoint()
    check_finds_planted_factor()
    check_reduction()
    check_screen_verdict()
    check_pipeline_stage()
    print("\nTOTAL FAILS:", len(FAILS), FAILS)
    raise SystemExit(1 if FAILS else 0)
