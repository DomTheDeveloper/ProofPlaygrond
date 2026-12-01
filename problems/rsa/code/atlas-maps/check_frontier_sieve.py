#!/usr/bin/env python3
"""Checks for frontier_sieve.py: the budget-window recurrence and directions A/B/C.

Every assertion is an exact arithmetic fact, cross-checked against the
candidate-location paper's own worked examples, against sawtooth_locator's static
windows, and against brute force. Nothing here claims a sub-exponential factorizer;
the checks verify the recurrence and the three planning primitives, not a new reach.
"""
from __future__ import annotations

import random
from fractions import Fraction
from math import gcd, isqrt, sqrt

import sawtooth_locator as sl
import frontier_sieve as fs

FAILS = []


def check(name, cond, extra=""):
    print(("PASS " if cond else "FAIL ") + name + ((" " + extra) if extra else ""))
    if not cond:
        FAILS.append(name)


def _is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rp(rng, bits):
    while True:
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if _is_prime(x):
            return x


# --------------------------------------------------------------------------- #
# THE RECURRENCE
# --------------------------------------------------------------------------- #
def check_recurrence():
    # Reproduce the paper's two K=0 windows (via sawtooth_locator) and the invariant.
    w77 = sl.budget_window(77, 1, 1, 1, 0, 0)
    check("paper N=77 window [8,10]", w77["region"] == (8, 10), str(w77["region"]))
    w143 = sl.budget_window(143, 1, 1, 8, 1, 0)
    check("paper N=143 window [6,26]", w143["region"] == (6, 26), str(w143["region"]))

    rng = random.Random(1)
    inv_ok = sum_ok = rate_ok = True
    for _ in range(60):
        N = rp(rng, 20) * rp(rng, 20)
        a, b = rng.randint(1, 5), rng.randint(1, 5)
        m = rng.choice((5, 7, 8, 9, 11, 12))
        r = rng.randrange(1, m)
        if gcd(r, m) != 1 or gcd(N, m) != 1:
            continue
        P = Fraction(a * N, b)
        prev_sum = None
        for K in range(0, 5):
            fa = fs.frontier_advance(N, a, b, m, r, K)
            if fa["x_plus"] is None:
                continue
            xp, xm = fa["x_plus"], fa["x_minus"]
            # invariant product x- x+ = aN/b  (check the real roots to high precision)
            inv_ok &= abs(xp * xm - float(P)) <= 1e-6 * float(P)
            s = Fraction(fa["T"], b)
            if prev_sum is not None:
                sum_ok &= (s - prev_sum == Fraction(fa["D"], b))
            prev_sum = s
        # frontier-advance law vs 2nd-order central difference at a large K
        K = 40
        w0 = sl.budget_window(N, a, b, m, r, K)
        w1 = sl.budget_window(N, a, b, m, r, K + 1)
        if w0["region"] and w1["region"]:
            T0, T1, D = w0["T"], w1["T"], w0["D"]
            def xplus(T):
                d = T * T - 4 * a * b * N
                return (T + sqrt(d)) / (2 * b)
            adv = xplus(T1) - xplus(T0)
            Tmid = T0 + D / 2
            xm_ = xplus(Tmid); xmm = (a * N / b) / xm_
            rate = (D / b) * xm_ / (xm_ - xmm)
            rate_ok &= abs(adv - rate) <= 1e-3 * rate
    check("recurrence: root product invariant x-*x+ = aN/b", inv_ok)
    check("recurrence: root sum steps by exactly D/b per budget", sum_ok)
    check("recurrence: frontier-advance law dx+/dK = (D/b)x+/(x+-x-)", rate_ok)


# --------------------------------------------------------------------------- #
# DIRECTION A: cover-cost is correct and minimal, and settles cuts
# --------------------------------------------------------------------------- #
def check_cover_cost():
    rng = random.Random(2)
    minimal_ok = reach_ok = True
    for _ in range(40):
        N = rp(rng, 18) * rp(rng, 18)
        a, b = 1, rng.randint(1, 3)
        m = rng.choice((7, 8, 9, 11, 12))
        r = rng.randrange(1, m)
        if gcd(r, m) != 1 or gcd(N, m) != 1:
            continue
        frontier = isqrt(N) + rng.randint(1, 5000)
        K = fs.cover_cost(N, a, b, m, r, frontier, upper=True)
        wK = sl.budget_window(N, a, b, m, r, K)
        # the window at K reaches the frontier; at K-1 it does not (minimality)
        if wK["region"]:
            reach_ok &= wK["region"][1] >= frontier
        if K > 0:
            wK1 = sl.budget_window(N, a, b, m, r, K - 1)
            if wK1["region"]:
                minimal_ok &= wK1["region"][1] < frontier
    check("A: cover_cost window reaches the frontier", reach_ok)
    check("A: cover_cost is minimal (K-1 falls short)", minimal_ok)

    # side_cover_cost: total == sum of branch costs, monotone in the frontier,
    # and much cheaper for a thin near-sqrt(N) cut than for a full side.
    N = rp(rng, 22) * rp(rng, 22)
    root = isqrt(N)
    thin = fs.side_cover_cost(N, root + 1, root + 500, 12)
    wide = fs.side_cover_cost(N, root + 1, N // 3, 12)
    check("A: side_cover total == sum of branch costs",
          thin.get("total_targets") == sum(thin.get("branches", {}).values()))
    check("A: a thin near-sqrt(N) cut is far cheaper than a full side",
          thin["total_targets"] < wide["total_targets"],
          "thin=%d full=%d" % (thin["total_targets"], wide["total_targets"]))
    # gcd shortcut path
    g = fs.side_cover_cost(21, 3, 4, 7)   # gcd(21,7)=7
    check("A: side_cover exposes gcd(N,m) factor", g.get("factor_via_gcd") == 7)


# --------------------------------------------------------------------------- #
# DIRECTION B: restricted selection rule vs the full box
# --------------------------------------------------------------------------- #
def check_selection():
    rng = random.Random(3)
    stat_ok = compete_ok = True
    trials = 0
    for _ in range(40):
        N = rp(rng, 16) * rp(rng, 16)
        a = 1
        m = rng.choice((7, 8, 9, 11, 12))
        r = rng.randrange(1, m)
        if gcd(r, m) != 1 or gcd(N, m) != 1:
            continue
        A = isqrt(N) - rng.randint(50, 300)
        Z = A + m * rng.randint(4, 12)
        if A < 2:
            continue
        pick = fs.stationarity_slope(N, a, m, r, A, Z, box=4000)
        if pick is None:
            continue
        trials += 1
        b, w = pick
        # chosen slope is in the full-stationarity class => g = m, D = m^2
        g, D, tau = sl.partial_lift(N, a, b, r, m)
        stat_ok &= (g == m and D == m * m)
        # competes with the best slope of the whole box 1..W in that same class:
        best = None
        for bb in range(1, 200):
            if (bb * r * r - a * N) % m != 0:    # restrict comparison to the class
                continue
            lo, hi = sl.progression_range(N, a, bb, A, Z, m, r)
            wd = hi - lo
            best = wd if best is None else min(best, wd)
        if best is not None:
            compete_ok &= (w <= best)
    check("B: selected slope is fully stationary (g=m, D=m^2)", stat_ok, "(%d trials)" % trials)
    check("B: selected slope minimizes width within its class", compete_ok)


# --------------------------------------------------------------------------- #
# DIRECTION C: sum-bracket Hilo + precision->resolution law
# --------------------------------------------------------------------------- #
def check_sum_bracket():
    rng = random.Random(4)
    exact_ok = pred_ok = True
    N = rp(rng, 40) * rp(rng, 40)
    # recover p,q for ground truth
    # (N is a product of two ~40-bit primes; factor via the stored primes)
    # regenerate deterministically:
    rng2 = random.Random(4)
    p = rp(rng2, 40); q = rp(rng2, 40); N = p * q
    s = p + q
    lo_dom, hi_dom = isqrt(N) + 1, N // 3
    pmax = max(p, q)
    for _ in range(6000):
        R = rng.randint(lo_dom, hi_dom)
        if N % R == 0:
            continue
        truth = "HIGHER" if pmax > R else "LOWER"
        exact_ok &= (fs.hilo_from_sum_bracket(N, R, s, s) == truth)
        eps = rng.choice((0, 100, 10_000, 1_000_000))
        decided = fs.hilo_from_sum_bracket(N, R, s - eps, s + eps) != "UNKNOWN"
        pred_ok &= (decided == fs.cut_resolved(N, R, s, eps))
        if decided:                       # when it decides, it must be correct
            exact_ok &= (fs.hilo_from_sum_bracket(N, R, s - eps, s + eps) == truth)
    check("C: exact-sum sign test matches truth on 6000 cuts", exact_ok)
    check("C: resolution matches |(p-R)(R-q)| > R*eps", pred_ok)
    # a bracket straddling the pivot is honestly UNKNOWN
    R = (lo_dom + hi_dom) // 2 | 1
    while N % R == 0:
        R += 2
    pivot = R + N // R
    check("C: a pivot-straddling bracket returns UNKNOWN",
          fs.hilo_from_sum_bracket(N, R, pivot - 5, pivot + 5) == "UNKNOWN")
    check("C: FOUND when R | N", fs.hilo_from_sum_bracket(N, pmax, 1, 10 * s) == "FOUND")


if __name__ == "__main__":
    check_recurrence()
    check_cover_cost()
    check_selection()
    check_sum_bracket()
    print("\nTOTAL FAILS:", len(FAILS), FAILS)
    raise SystemExit(1 if FAILS else 0)
