#!/usr/bin/env python3
"""Checks for heuristic_screen.py, cross-validated against the constant-floors paper.

Verifies the re-implemented band certificate (Theorem 1), the 0-through-32 spectrum
(Theorem 2), the six-coordinate catalogue census, the mod-144 Fermat-wheel survivor
counts, and that the screen's verdicts match the paper's own examples (constants
dropped, the mod-144 wheel useful vs a bare loop but exactly redundant vs a solver
already using it).
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt

import heuristic_screen as hs

FAILS = []


def check(name, cond, extra=""):
    print(("PASS " if cond else "FAIL ") + name + ((" " + extra) if extra else ""))
    if not cond:
        FAILS.append(name)


def check_band_certificate():
    check("constant_floor([(1,0),(0,1)]) == 2 (the missing two)",
          hs.constant_floor([(1, 0), (0, 1)]) == 2)
    check("constant_floor([(157/66,222/66)]) == 32 (top witness)",
          hs.constant_floor([(F(157, 66), F(222, 66))]) == 32)
    check("constant_floor([(1/2,3/2)], R=9) == 3", hs.constant_floor([(F(1, 2), F(3, 2))], 9) == 3)
    check("constant_floor([(1,-1)]) == 0", hs.constant_floor([(1, -1)]) == 0)
    check("constant_floor([(3,-5)]) is None (crosses a floor)", hs.constant_floor([(3, -5)]) is None)


def check_spectrum():
    check("maximum_constant_floor(2) == 32", hs.maximum_constant_floor(2) == 32)
    check("maximum_constant_floor(9) == 3", hs.maximum_constant_floor(9) == 3)
    check("maximum_constant_floor(100) == 0", hs.maximum_constant_floor(100) == 0)
    # every k in 0..32 is attained (paper's (99,140)*scale construction)
    ok = hs.constant_floor([(F(1, 2), 0)]) == 0
    for k in range(1, 33):
        den = 1
        while True:
            num = isqrt((k * den * den) // 55440) + 1
            if 57122 * num * num < (k + 1) * den * den:
                break
            den *= 2
        scale = F(num, den)
        ok &= hs.constant_floor([(99 * scale, 140 * scale)]) == k
    check("every floor 0..32 is attained on r in (1,2)", ok)


def check_catalogue():
    ordered, allp = Counter(), Counter()
    for a, b, c, d in combinations(hs.COORDS, 4):
        for i, (x, y, z, w) in enumerate((((a, b, c, d)), (a, c, b, d), (a, d, b, c))):
            v = hs.constant_floor([hs._diff(x, y), hs._diff(z, w)])
            allp[v] += 1
            if i == 0:
                ordered[v] += 1
    check("ordered catalogue census {0:4,1:3,2:1,3:1,None:6}",
          dict(ordered) == {0: 4, 1: 3, 2: 1, 3: 1, None: 6}, str(dict(ordered)))
    check("all-matchings census {0:10,1:10,2:3,3:3,None:19}",
          dict(allp) == {0: 10, 1: 10, 2: 3, 3: 3, None: 19}, str(dict(allp)))


def check_fermat_wheel():
    counts = Counter()
    for n in range(288):
        if gcd(n, 6) != 1:
            continue
        counts[len(hs.fermat_survivors(n, 144))] += 1
    check("mod-144 survivor counts {8:48, 12:48} over units mod 288",
          dict(counts) == {8: 48, 12: 48}, str(dict(counts)))


def check_screen_verdicts():
    seen = {}
    v, _ = hs.screen("const2", forms=[hs._diff("q", "s"), hs._diff("M", "u")], from_N=True, seen=seen)
    check("screen drops a constant equation", v == hs.DROP_CONSTANT)
    v, _ = hs.screen("needs pq", forms=[(3, -5)], from_N=False, seen=seen)
    check("screen drops a not-from-N proposal", v == hs.DROP_NOT_FROM_N)
    N = 1000003 * 1000033
    wheel = hs.fermat_survivors(N, 144)
    v, d = hs.screen("wheel vs bare", from_N=True, proposal_survivors=wheel,
                     baseline_survivors=frozenset(range(144)))
    check("screen: mod-144 wheel is worth timing vs a bare loop", v == hs.WORTH_TIMING,
          "prunes %d" % d.get("eliminates_beyond_solver", -1))
    v, d = hs.screen("wheel vs wheel", from_N=True, proposal_survivors=wheel, baseline_survivors=wheel)
    check("screen: mod-144 wheel is redundant vs a solver already using it", v == hs.REDUNDANT)
    # duplicate detection
    seen2 = {}
    hs.screen("A", forms=[(1, 2)], from_N=False, seen=seen2)   # constant? check it is not, so it registers
    # (1,2): A=1,B=4,C=4 f=r+4+4/r on (1,2): min ~ 9 at r=2.., floor varies? ensure dedup path by reusing a varying form
    seen3 = {}
    hs.screen("F1", forms=[(3, -5)], from_N=True, seen=seen3)
    v, d = hs.screen("F2-dup", forms=[(3, -5)], from_N=True, seen=seen3)
    check("screen drops an (A,B,C) duplicate", v == hs.DROP_DUPLICATE)


if __name__ == "__main__":
    check_band_certificate()
    check_spectrum()
    check_catalogue()
    check_fermat_wheel()
    check_screen_verdicts()
    print("\nTOTAL FAILS:", len(FAILS), FAILS)
    raise SystemExit(1 if FAILS else 0)
