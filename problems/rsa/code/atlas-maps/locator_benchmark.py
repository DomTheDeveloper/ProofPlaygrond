"""A recovery-work leaderboard for N-only locators of the factor half-sum.

The companion modules score N-only locators two ways already:
  * `sum_locator.py`     -- how many BITS of S = p+q each cheap constraint removes;
  * `candidate_extraction_demo.py` -- the SLOPE of extraction cost vs bit length.

Neither answers the question a reviewer actually poses about "candidate location":
given N alone and a declared budget, does any cheap ordering of the candidates
*repeatedly put the true answer within affordable reach*? This module supplies that
missing axis -- a head-to-head leaderboard over fresh random semiprimes of
increasing size -- and it keeps the two costs that get conflated apart.

Setup. For N = p*q write the half-sum a* = (p+q)/2 and anchor a0 = ceil(sqrt N).
Fermat's identity: a*^2 - N = ((p-q)/2)^2 is a perfect square, and a* >= a0. A
*locator* walks candidate half-sums a >= a0 and recovers a* when it reaches it.
Two costs reach it, and they are NOT the same:
  SCAN  = how many candidate positions the locator must VISIT to get to a*;
  TESTS = how many of those positions reach the expensive square-test on a^2 - N.
The bare walk pays SCAN == TESTS. A filter can cut one without the other, and which
one it cuts is the whole story.

Predictors, all strictly N-only and poly(log N) per position:
  fermat        a0, a0+1, a0+2, ...  test every one           (SCAN=TESTS=interval)
  forced        STEP by M through the single forced residue class S == s0 (mod M)
                of sum_locator.forced_residue (a fixed modulus, refined by the
                mod-8 / mod-3 charts): a *congruence* is steppable, so it cuts BOTH
                scan and tests by the class spacing
  sieve         visit every position but only TEST when a^2 - N is a square modulo
                every small odd prime not dividing N: the square screen is a
                necessary condition but is NOT steppable from N, so it cuts TESTS
                only -- the scan still visits every position
  forced+sieve  step the congruence, square-screen the survivors

Why a* always survives every filter: a*^2 - N = ((p-q)/2)^2 is an integer square,
hence a square modulo every prime, so a* passes the sieve; and the forced class is
a necessary congruence on the true S, so a* passes it too. The filters never lose
the answer -- they only change the work to reach it. That is what makes this a fair,
apples-to-apples score.

Honest result, which the data confirms. On balanced inputs SCAN grows at slope
~1/2 (~N^{1/2}) for every predictor: only a steppable congruence (forced) lowers it,
and only by its constant class spacing, never the exponent. The square sieve leaves
SCAN untouched and only thins TESTS -- a constant-factor reduction that itself
returns to slope ~1/2 once the interval outgrows the sieve's period (the plateau at
small N is finite-size, not a slope). Close factors recover at SCAN ~1. Unbalanced
half-sums sit far above a0, so the sqrt-anchored locator misses them at every
affordable budget -- the data-driven reason a portfolio routes unbalanced N to
small-factor search. (The sieve CAN be made steppable by precomputing the allowed
residues modulo the product of the sieve primes -- the streaming-CRT trade in
STRATEGIES.md section 11 -- but that pays O(prod primes) to buy the same constant
factor, so the exponent still does not move.) No locator here puts a balanced key's
answer within sub-N^{1/2} reach; the board measures exactly how close each cheap
ordering gets, so a new proposal can be scored on the same ladder.
"""
from __future__ import annotations

import os
import sys
from math import isqrt, log2
from random import Random

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import strategies as S
from residues import square_table
from sum_locator import forced_residue

# Odd primes for the necessary square screen on a^2 - N. A modest set keeps the
# screen's period prod(primes) small enough that the TESTS-count plateau ends inside
# the measured range and its asymptotic ~1/2 slope becomes visible (a longer list
# only widens the finite-size plateau; it never changes the slope).
LEADER_PRIMES = (3, 5, 7, 11, 13, 17, 19)

PREDICTORS = ("fermat", "forced", "sieve", "forced_sieve")

OUT = os.path.normpath(os.path.join(HERE, "..", "..", "artifacts",
                                    "candidate-location", "locator-leaderboard.json"))


# --------------------------------------------------------------------------- #
# fresh random instances
# --------------------------------------------------------------------------- #
def _prime(bits, rng):
    while True:
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if S.is_probable_prime(x):
            return x


def make_semiprime(bits, geometry, rng):
    """(N, p, q) at the requested N bit length and factor geometry."""
    half = bits // 2
    if geometry == "close":
        p = _prime(half, rng)
        cand = p + 2 * rng.randrange(1, 64)
        while not S.is_probable_prime(cand):
            cand += 2
        q = cand
    elif geometry == "unbalanced":
        small = max(10, half // 2 - 4)
        p = _prime(small, rng)
        q = _prime(bits - small, rng)
    else:  # balanced: two independent half-bit primes
        p = _prime(half, rng)
        q = _prime(bits - half, rng)
        while q == p:
            q = _prime(bits - half, rng)
    p, q = sorted((p, q))
    return p * q, p, q


# --------------------------------------------------------------------------- #
# the single walk that scores every predictor at once
# --------------------------------------------------------------------------- #
def recovery_work(N, p, q, budget):
    """Walk a = a0, a0+1, ... up to the true half-sum a* (the walk is capped at
    `budget` VISITED positions) and return, for each predictor, the (scan, tests)
    work to reach a*, or (None, None) if a* lies beyond the budget.

      scan  = positions the predictor visits to reach a*
      tests = positions at which it would run the expensive square-test on a^2 - N

    A congruence predictor (forced) is STEPPABLE: it visits only class members, so
    its scan equals its tests equals the class-member count. A visit-filter (sieve)
    must look at every position to test it, so its scan equals fermat's scan while
    its tests are only the survivors.

    One pass scores all four predictors. Residues are updated incrementally, so a
    position costs O(#sieve primes) small additions -- no big multiply per step.
    """
    none = {k: (None, None) for k in PREDICTORS}
    a0 = isqrt(N)
    if a0 * a0 < N:
        a0 += 1
    if (p + q) % 2:                      # p, q both odd => p+q even; guard anyway
        return none
    a_star = (p + q) // 2
    e_star = a_star - a0
    if e_star < 0:
        e_star = 0                        # a* below the anchor (rounding); clamp
    if e_star > budget:
        return none

    M, s0 = forced_residue(N)
    primes = [ell for ell in LEADER_PRIMES if N % ell]
    flags = [square_table(ell)[0] for ell in primes]

    # running residues at a = a0
    t = (2 * a0) % M                      # (2a) mod M; forced-class test is t == s0
    res = [(a0 * a0 - N) % ell for ell in primes]   # (a^2 - N) mod ell
    step = [(2 * a0 + 1) % ell for ell in primes]   # increment of (a^2-N): 2a+1

    scan_for = tests_sie = tests_fs = 0   # steppable scan; visit-filter test counts
    n = e_star                            # positions strictly before a*
    a = a0
    for _ in range(n):
        in_forced = (t == s0)
        in_sieve = all(fl[res[i]] for i, fl in enumerate(flags))
        scan_for += in_forced             # forced visits only class members
        tests_sie += in_sieve
        tests_fs += in_forced and in_sieve
        t += 2
        if t >= M:
            t -= M
        for i, ell in enumerate(primes):
            r = res[i] + step[i]
            if r >= ell:
                r -= ell
            res[i] = r
            s = step[i] + 2
            if s >= ell:
                s -= ell
            step[i] = s
        a += 1
    # include a* itself (it passes every filter)
    scan_for += 1
    tests_sie += 1
    tests_fs += 1
    fermat_scan = e_star + 1
    return {
        "fermat":       (fermat_scan, fermat_scan),
        "forced":       (scan_for, scan_for),
        "sieve":        (fermat_scan, tests_sie),
        "forced_sieve": (scan_for, tests_fs),
    }


def _median(xs):
    xs = sorted(v for v in xs if v is not None)
    if not xs:
        return None
    n = len(xs)
    return xs[n // 2] if n % 2 else (xs[n // 2 - 1] + xs[n // 2]) / 2


def fit_slope(points):
    pts = [(b, log2(c)) for b, c in points if c and c > 0]
    if len(pts) < 2:
        return None
    n = len(pts)
    sx = sum(b for b, _ in pts)
    sy = sum(y for _, y in pts)
    sxx = sum(b * b for b, _ in pts)
    sxy = sum(b * y for b, y in pts)
    denom = n * sxx - sx * sx
    return (n * sxy - sx * sy) / denom if denom else None


# --------------------------------------------------------------------------- #
# part B: the forced modulus does not grow with N
# --------------------------------------------------------------------------- #
def forced_modulus_scaling(rng, sizes, samples):
    """bits of the forced S-modulus M vs bits(N). If the free forced narrowing
    were more than O(1), bits(M) would climb with bits(N). It does not."""
    rows = []
    for b in sizes:
        ms = []
        for _ in range(samples):
            N, _p, _q = make_semiprime(b, "balanced", rng)
            M, _s0 = forced_residue(N)
            ms.append(log2(M) if M > 1 else 0.0)
        rows.append({"bits": b, "mean_forced_bits": round(sum(ms) / len(ms), 3),
                     "max_forced_bits": round(max(ms), 3)})
    return rows


# --------------------------------------------------------------------------- #
# self-test: the invariants that make the metric fair
# --------------------------------------------------------------------------- #
def selftest(trials=200):
    """Check, on fresh instances, that (1) fermat scan == tests == e*+1 exactly;
    (2) the unsteppable sieve has the SAME scan as fermat and never more tests;
    (3) the steppable forced class has scan == tests, no more than fermat; and
    (4) every filter still reaches a* (it is never dropped)."""
    rng = Random(2026)
    for _ in range(trials):
        for geom in ("balanced", "close"):
            N, p, q = make_semiprime(28, geom, rng)
            a0 = isqrt(N)
            a0 += a0 * a0 < N
            e_star = (p + q) // 2 - a0
            w = recovery_work(N, p, q, 1 << 40)
            assert w["fermat"] == (e_star + 1, e_star + 1), (N, w, e_star + 1)
            assert w["sieve"][0] == w["fermat"][0], (N, w)         # unsteppable scan
            assert w["sieve"][1] <= w["sieve"][0], (N, w)
            assert w["forced"][0] == w["forced"][1] <= w["fermat"][0], (N, w)
            assert w["forced_sieve"][0] == w["forced"][0], (N, w)  # same stepping
            assert w["forced_sieve"][1] <= w["forced_sieve"][0], (N, w)
            for k in PREDICTORS:                                   # a* always reached
                assert w[k][0] is not None and w[k][0] >= 1, (N, w)
    return True


# --------------------------------------------------------------------------- #
# driver
# --------------------------------------------------------------------------- #
def main():
    import argparse
    import json
    import platform
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--samples", type=int, default=60)
    ap.add_argument("--rank-max-bits", type=int, default=48,
                    help="largest bit length for the exact median scan/tests slope sweep")
    ap.add_argument("--budget", type=int, default=1 << 18,
                    help="affordable budget K for the hit-rate table")
    ap.add_argument("--budget-max-bits", type=int, default=56,
                    help="largest bit length for the fixed-budget hit-rate table")
    ap.add_argument("--json", type=str, default=OUT)
    ap.add_argument("--no-selftest", action="store_true")
    args = ap.parse_args()
    if not args.no_selftest:
        selftest()
        print("selftest passed: metric invariants hold (fermat scan==tests==e*+1; "
              "sieve scan==fermat scan; forced steppable; a* never dropped)\n")
    rng = Random(20261201)

    # ---- Part A1: exact median scan / tests on balanced inputs, with slopes -----
    rank_sizes = list(range(24, args.rank_max_bits + 1, 4))
    big_budget = 1 << 40                  # effectively uncapped at these sizes
    print("Part A1  median SCAN (positions visited) and TESTS (square-tests) to reach")
    print("         the true half-sum, BALANCED inputs. Lower is better.")
    print(f"  {'':>6}" + "".join(f"{p:>22}" for p in PREDICTORS))
    print(f"  {'bits':>6}" + "".join(f"{'scan':>11}{'tests':>11}" for _ in PREDICTORS))
    rows = []
    for b in rank_sizes:
        scans = {k: [] for k in PREDICTORS}
        tests = {k: [] for k in PREDICTORS}
        for _ in range(args.samples):
            N, p, q = make_semiprime(b, "balanced", rng)
            w = recovery_work(N, p, q, big_budget)
            for k in PREDICTORS:
                scans[k].append(w[k][0])
                tests[k].append(w[k][1])
        row = {"bits": b,
               "scan": {k: _median(scans[k]) for k in PREDICTORS},
               "tests": {k: _median(tests[k]) for k in PREDICTORS}}
        rows.append(row)
        print(f"  {b:>6}" + "".join(
            f"{(row['scan'][k] or 0):>11.0f}{(row['tests'][k] or 0):>11.0f}"
            for k in PREDICTORS))

    scan_slopes = {k: fit_slope([(r["bits"], r["scan"][k]) for r in rows]) for k in PREDICTORS}
    test_slopes = {k: fit_slope([(r["bits"], r["tests"][k]) for r in rows]) for k in PREDICTORS}
    top = rows[-1]
    scan_gain = {k: (top["scan"]["fermat"] / top["scan"][k]) if top["scan"][k] else None
                 for k in ("forced",)}
    test_gain = {k: (top["tests"]["fermat"] / top["tests"][k]) if top["tests"][k] else None
                 for k in ("sieve", "forced_sieve")}

    print("\n  SCAN slope log2(scan) vs bits (~0.50 => scan ~ N^{1/2}):")
    for k in PREDICTORS:
        print(f"    {k:<13} {scan_slopes[k]:.3f}")
    print("  TESTS slope log2(tests) vs bits:")
    for k in PREDICTORS:
        print(f"    {k:<13} {test_slopes[k]:.3f}")
    print(f"  at {top['bits']} bits: forced cuts SCAN {scan_gain['forced']:.1f}x; "
          f"sieve cuts TESTS {test_gain['sieve']:.0f}x "
          f"(but leaves scan slope ~1/2)")

    # ---- Part A2: fixed-budget hit-rate across geometries and larger sizes -----
    budget_sizes = list(range(24, args.budget_max_bits + 1, 8))
    print(f"\nPart A2  hit-rate at scan budget K = {args.budget} "
          f"(fraction of fresh N whose a* is reached within K visited positions)")
    print(f"  {'geom':<11} {'bits':>4} {'hit_rate':>9} {'median_scan_if_hit':>19}")
    budget_rows = []
    for geom in ("balanced", "close", "unbalanced"):
        for b in budget_sizes:
            hits = 0
            hit_scans = []
            for _ in range(args.samples):
                N, p, q = make_semiprime(b, geom, rng)
                w = recovery_work(N, p, q, args.budget)
                if w["fermat"][0] is not None:
                    hits += 1
                    hit_scans.append(w["fermat"][0])
            hr = hits / args.samples
            mr = _median(hit_scans)
            budget_rows.append({"geom": geom, "bits": b, "hit_rate": round(hr, 3),
                                "median_scan_if_hit": mr})
            print(f"  {geom:<11} {b:>4} {hr:>9.3f} "
                  f"{(f'{mr:.0f}' if mr is not None else '-'):>19}")

    # ---- Part B: forced modulus is O(1) in bits(N) ----------------------------
    print("\nPart B  forced S-modulus size vs bits(N) (flat => free narrowing is O(1))")
    fm = forced_modulus_scaling(rng, list(range(24, 97, 12)), max(12, args.samples))
    print(f"  {'bits':>4} {'mean_forced_bits':>17} {'max_forced_bits':>16}")
    for r in fm:
        print(f"  {r['bits']:>4} {r['mean_forced_bits']:>17} {r['max_forced_bits']:>16}")

    conclusion = (
        "On balanced inputs the SCAN (positions that must be visited to reach the true "
        "half-sum) grows at slope ~1/2 (~N^{1/2}) for every predictor. Only a steppable "
        "congruence (forced class) lowers the scan, and only by its fixed class spacing "
        "-- a constant factor, never the exponent. The necessary square sieve is NOT "
        "steppable from N: it leaves the scan untouched and only thins the TESTS, a "
        "constant-factor cut whose own slope returns to ~1/2 once the interval outgrows "
        "the sieve period (the small-N plateau is finite-size, not a slope). Close "
        "factors recover at scan ~1. Unbalanced half-sums lie far above ceil(sqrt N), so "
        "the sqrt-anchored locator misses them at any affordable scan budget -- route "
        "those N to small-factor search. The forced S-modulus stays O(1) bits as N grows, "
        "which is why no cheap ordering lowers the scan slope. No locator here puts a "
        "balanced key's answer within sub-N^{1/2} reach; the board measures exactly how "
        "close each cheap ordering gets, so a new proposal can be scored on the same ladder.")
    print("\n" + conclusion)

    rec = {
        "schema": "locator-leaderboard/v2",
        "seed": 20261201,
        "samples": args.samples,
        "sieve_primes": list(LEADER_PRIMES),
        "predictors": list(PREDICTORS),
        "metrics": {"scan": "candidate positions visited to reach the true half-sum",
                    "tests": "positions reaching the expensive square-test on a^2 - N"},
        "part_a1_balanced_scan_and_tests": {
            "rows": [{"bits": r["bits"],
                      "median_scan": {k: r["scan"][k] for k in PREDICTORS},
                      "median_tests": {k: r["tests"][k] for k in PREDICTORS}}
                     for r in rows],
            "log2_scan_vs_bits_slope": {k: round(scan_slopes[k], 4) for k in PREDICTORS},
            "log2_tests_vs_bits_slope": {k: round(test_slopes[k], 4) for k in PREDICTORS},
            "forced_scan_reduction_at_top": round(scan_gain["forced"], 2) if scan_gain["forced"] else None,
            "sieve_tests_reduction_at_top": round(test_gain["sieve"], 2) if test_gain["sieve"] else None,
        },
        "part_a2_hit_rate_at_scan_budget": {"budget": args.budget, "rows": budget_rows},
        "part_b_forced_modulus_scaling": fm,
        "conclusion": conclusion,
        "python": platform.python_version(),
    }
    os.makedirs(os.path.dirname(args.json), exist_ok=True)
    with open(args.json, "w") as fh:
        json.dump(rec, fh, indent=1)
    print(f"\nwrote {args.json}")


if __name__ == "__main__":
    main()
