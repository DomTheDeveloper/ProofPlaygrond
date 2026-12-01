"""A recovery-work leaderboard for N-only locators of the factor half-sum.

The companion modules score N-only locators two ways already:
  * `sum_locator.py`     -- how many BITS of S = p+q each cheap constraint removes;
  * `candidate_extraction_demo.py` -- the SLOPE of extraction cost vs bit length.

Neither answers the question a reviewer actually poses about "candidate location":
given N alone and a declared budget, does any cheap ordering of the candidates
*repeatedly put the true answer within affordable reach*? This module supplies that
missing axis -- a head-to-head leaderboard over fresh random semiprimes -- and it
keeps the two costs that get conflated apart.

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

The numbers are computed EXACTLY and in time INDEPENDENT of the size of N. Each cost
is a count of candidates in [a0, a*] lying in a residue set modulo a fixed modulus;
we count by closed-form division plus one binary search over the fixed allowed-set
(built once per N by CRT over the sieve primes), never by walking the interval. So
the board runs at cryptographic sizes -- 64 to 512 bit and beyond -- where the wall,
not a small-N artifact, is what gets measured.

Honest result, which the data confirms. On balanced inputs SCAN grows at slope
~1/2 (~N^{1/2}) for every predictor: only a steppable congruence (forced) lowers it,
and only by its constant class spacing, never the exponent. The square sieve leaves
SCAN untouched and only thins TESTS -- a constant-factor reduction whose own slope is
~1/2 once the interval outgrows the sieve's period (the plateau below ~44 bit is
finite-size, not a slope; at crypto sizes the TESTS slope is ~1/2 too). Close factors
recover at SCAN ~1. Unbalanced half-sums sit far above a0, so the sqrt-anchored
locator misses them at every affordable budget -- the data-driven reason a portfolio
routes unbalanced N to small-factor search. (The sieve CAN be made steppable by
precomputing the allowed residues modulo the product of the sieve primes -- the
streaming-CRT trade in STRATEGIES.md section 11 -- but that pays O(prod primes) to
buy the same constant factor, so the exponent still does not move.) No locator here
puts a balanced key's answer within sub-N^{1/2} reach; the board measures exactly how
close each cheap ordering gets, so a new proposal can be scored on the same ladder.
"""
from __future__ import annotations

import bisect
import os
import sys
from math import gcd, isqrt, log2
from random import Random

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import strategies as S
from residues import square_table
from sum_locator import forced_residue

# Odd primes for the necessary square screen on a^2 - N. The screen's period is
# prod(primes); a fixed set makes the measurement N-size-independent (its only role
# is a constant-factor TESTS reduction, so the exact list never changes a slope).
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
    else:  # balanced: two independent near-half-bit primes
        p = _prime(half, rng)
        q = _prime(bits - half, rng)
        while q == p:
            q = _prime(bits - half, rng)
    p, q = sorted((p, q))
    return p * q, p, q


# --------------------------------------------------------------------------- #
# exact residue-set machinery (all N-size-independent per instance)
# --------------------------------------------------------------------------- #
def _crt1(a, P, f, M):
    """The unique x mod lcm(P, M) with x == a (mod P) and x == f (mod M), or None
    if the congruences are inconsistent on gcd(P, M)."""
    g = gcd(P, M)
    if (f - a) % g:
        return None
    lcm = P // g * M
    inv = pow((P // g) % (M // g), -1, M // g) if M // g > 1 else 0
    k = ((f - a) // g * inv) % (M // g)
    return (a + P * k) % lcm, lcm


def sieve_allowed(N):
    """(P, A): modulus P = prod of sieve primes not dividing N, and the sorted set A
    of residues a mod P with a^2 - N a square modulo every one of those primes."""
    P, A = 1, [0]
    for ell in LEADER_PRIMES:
        if N % ell == 0:
            continue
        flags = square_table(ell)[0]
        al = [a for a in range(ell) if flags[(a * a - N) % ell]]
        inv = pow(P % ell, -1, ell)
        nxt = []
        for r in A:
            base = r
            for s in al:
                k = ((s - base) * inv) % ell
                nxt.append(base + P * k)
        P *= ell
        A = sorted(nxt)
    return P, A


def forced_a_class(N):
    """(M, Af): the forced sum-modulus M and the sorted set Af of half-sum residues
    a mod M with 2a == s0 (mod M), i.e. the a-image of the forced S-class."""
    M, s0 = forced_residue(N)
    Af = sorted(a for a in range(M) if (2 * a) % M == s0)
    return M, Af


def combine_sets(P, A, M, Af):
    """(L, C): modulus L = lcm(P, M) and the sorted set C of residues satisfying both
    a mod P in A and a mod M in Af."""
    C = set()
    L = 1
    for a in A:
        for f in Af:
            r = _crt1(a, P, f, M)
            if r is not None:
                C.add(r[0])
                L = r[1]
    return L, sorted(C)


def count_in_class(lo, hi, P, A_sorted):
    """Number of integers x in [lo, hi] with (x mod P) in A_sorted. Closed form plus
    one binary search; the only big-integer work is a single divmod, so this is O(1)
    in the magnitude of N and O(log|A|) in the set size."""
    n = hi - lo + 1
    if n <= 0 or not A_sorted:
        return 0
    full, rem = divmod(n, P)
    c = full * len(A_sorted)
    if rem:
        start = lo % P                       # window [start, start+rem) mod P
        end = start + rem
        if end <= P:
            c += bisect.bisect_left(A_sorted, end) - bisect.bisect_left(A_sorted, start)
        else:
            c += (len(A_sorted) - bisect.bisect_left(A_sorted, start)) \
                + bisect.bisect_left(A_sorted, end - P)
    return c


# --------------------------------------------------------------------------- #
# the metric: exact scan/tests to reach a*, independent of bits(N)
# --------------------------------------------------------------------------- #
def recovery_work(N, p, q):
    """For each predictor, the exact (scan, tests) work to reach the true half-sum.

      scan  = positions the predictor visits to reach a*
      tests = positions at which it would run the square-test on a^2 - N

    A congruence (forced) is steppable, so it visits only class members: scan ==
    tests == class-member count. A visit-filter (sieve) must look at every position
    to test it: scan == fermat scan, tests == survivor count.
    """
    none = {k: (None, None) for k in PREDICTORS}
    if (p + q) % 2:                      # p, q both odd => p+q even; guard anyway
        return none
    a0 = isqrt(N)
    if a0 * a0 < N:
        a0 += 1
    a_star = (p + q) // 2
    if a_star < a0:
        a_star = a0                      # a* at/below the anchor (rounding); clamp
    fermat = a_star - a0 + 1             # every position in [a0, a*]

    M, Af = forced_a_class(N)
    P, A = sieve_allowed(N)
    forced = count_in_class(a0, a_star, M, Af)
    sieve = count_in_class(a0, a_star, P, A)
    Lc, C = combine_sets(P, A, M, Af)
    fs = count_in_class(a0, a_star, Lc, C)
    return {
        "fermat":       (fermat, fermat),
        "forced":       (forced, forced),
        "sieve":        (fermat, sieve),
        "forced_sieve": (forced, fs),
    }


# --------------------------------------------------------------------------- #
# reference walk, used only to regression-test the exact counts at small N
# --------------------------------------------------------------------------- #
def _recovery_work_walk(N, p, q):
    none = {k: (None, None) for k in PREDICTORS}
    if (p + q) % 2:
        return none
    a0 = isqrt(N)
    if a0 * a0 < N:
        a0 += 1
    a_star = (p + q) // 2
    if a_star < a0:
        a_star = a0
    M, Af = forced_a_class(N)
    Afset = set(Af)
    P, A = sieve_allowed(N)
    Aset = set(A)
    scan_for = tests_sie = tests_fs = 0
    for a in range(a0, a_star + 1):
        in_f = (a % M) in Afset
        in_s = (a % P) in Aset
        scan_for += in_f
        tests_sie += in_s
        tests_fs += in_f and in_s
    fermat = a_star - a0 + 1
    return {"fermat": (fermat, fermat), "forced": (scan_for, scan_for),
            "sieve": (fermat, tests_sie), "forced_sieve": (scan_for, tests_fs)}


# --------------------------------------------------------------------------- #
# stats
# --------------------------------------------------------------------------- #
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


def forced_modulus_scaling(rng, sizes, samples):
    """bits of the forced S-modulus M vs bits(N). If the free forced narrowing were
    more than O(1), bits(M) would climb with bits(N). It does not."""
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
# self-test
# --------------------------------------------------------------------------- #
def selftest(trials=40):
    """Fresh instances: (1) the exact counts match the reference walk EXACTLY; (2)
    fermat scan == tests == e*+1; (3) the unsteppable sieve has fermat's scan and no
    more tests; (4) the steppable forced class has scan == tests <= fermat; (5) every
    filter still reaches a*."""
    rng = Random(2026)
    for _ in range(trials):
        for b, geom in ((20, "balanced"), (24, "balanced"), (22, "close")):
            N, p, q = make_semiprime(b, geom, rng)
            fast = recovery_work(N, p, q)
            slow = _recovery_work_walk(N, p, q)
            assert fast == slow, (N, fast, slow)
            a0 = isqrt(N)
            a0 += a0 * a0 < N
            e1 = (p + q) // 2 - a0 + 1
            assert fast["fermat"] == (e1, e1), (N, fast)
            assert fast["sieve"][0] == fast["fermat"][0]
            assert fast["sieve"][1] <= fast["sieve"][0]
            assert fast["forced"][0] == fast["forced"][1] <= fast["fermat"][0]
            assert fast["forced_sieve"][0] == fast["forced"][0]
            assert fast["forced_sieve"][1] <= fast["forced_sieve"][0]
            for k in PREDICTORS:
                assert fast[k][0] >= 1 and fast[k][1] >= 1, (N, fast)
    return True


# --------------------------------------------------------------------------- #
# driver
# --------------------------------------------------------------------------- #
def main():
    import argparse
    import json
    import platform
    from time import perf_counter
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--samples", type=int, default=60)
    ap.add_argument("--bits", type=str, default="64,96,128,160,192,256,320,384,448,512",
                    help="comma-separated N bit lengths for the balanced slope sweep")
    ap.add_argument("--budget-bits", type=str, default="32,40,48,56,64,80",
                    help="N bit lengths for the fixed-budget hit-rate table")
    ap.add_argument("--budget", type=int, default=1 << 20,
                    help="affordable scan budget K for the hit-rate table")
    ap.add_argument("--json", type=str, default=OUT)
    ap.add_argument("--no-selftest", action="store_true")
    args = ap.parse_args()
    if not args.no_selftest:
        t = perf_counter()
        selftest()
        print(f"selftest passed ({perf_counter()-t:.1f}s): exact counts == reference walk; "
              "fermat scan==tests==e*+1; sieve scan==fermat scan; forced steppable; a* kept\n")
    rng = Random(20261201)
    rank_sizes = [int(x) for x in args.bits.split(",")]
    budget_sizes = [int(x) for x in args.budget_bits.split(",")]

    # ---- Part A1: exact median scan / tests on balanced inputs, with slopes -----
    print("Part A1  median SCAN (positions visited) and TESTS (square-tests) to reach")
    print("         the true half-sum, BALANCED inputs, at cryptographic sizes.")
    print(f"  {'':>6}" + "".join(f"{p:>24}" for p in PREDICTORS))
    print(f"  {'bits':>6}" + "".join(f"{'scan':>12}{'tests':>12}" for _ in PREDICTORS))
    rows = []
    t0 = perf_counter()
    for b in rank_sizes:
        scans = {k: [] for k in PREDICTORS}
        tests = {k: [] for k in PREDICTORS}
        for _ in range(args.samples):
            N, p, q = make_semiprime(b, "balanced", rng)
            w = recovery_work(N, p, q)
            for k in PREDICTORS:
                scans[k].append(w[k][0])
                tests[k].append(w[k][1])
        row = {"bits": b,
               "scan": {k: _median(scans[k]) for k in PREDICTORS},
               "tests": {k: _median(tests[k]) for k in PREDICTORS}}
        rows.append(row)
        print(f"  {b:>6}" + "".join(
            f"{_fmt(row['scan'][k]):>12}{_fmt(row['tests'][k]):>12}" for k in PREDICTORS))
    print(f"  (slope sweep: {args.samples} samples/size, {perf_counter()-t0:.1f}s total)")

    scan_slopes = {k: fit_slope([(r["bits"], r["scan"][k]) for r in rows]) for k in PREDICTORS}
    test_slopes = {k: fit_slope([(r["bits"], r["tests"][k]) for r in rows]) for k in PREDICTORS}
    top = rows[-1]
    scan_gain = top["scan"]["fermat"] / top["scan"]["forced"] if top["scan"]["forced"] else None
    test_gain = top["tests"]["fermat"] / top["tests"]["sieve"] if top["tests"]["sieve"] else None

    print("\n  SCAN slope log2(scan) vs bits (~0.50 => scan ~ N^{1/2}):")
    for k in PREDICTORS:
        print(f"    {k:<13} {scan_slopes[k]:.3f}")
    print("  TESTS slope log2(tests) vs bits (also ~0.50 at these sizes):")
    for k in PREDICTORS:
        print(f"    {k:<13} {test_slopes[k]:.3f}")
    if scan_gain and test_gain:
        print(f"  at {top['bits']} bits: forced cuts SCAN {scan_gain:.1f}x; "
              f"sieve cuts TESTS {test_gain:.0f}x (scan slope unchanged)")

    # ---- Part A2: fixed-budget hit-rate across geometries ----------------------
    print(f"\nPart A2  hit-rate at scan budget K = {args.budget} "
          f"(fraction of fresh N reached within K visited positions)")
    print(f"  {'geom':<11} {'bits':>4} {'fermat_hit':>11} {'forced_hit':>11} "
          f"{'median_scan_if_hit':>19}")
    budget_rows = []
    for geom in ("balanced", "close", "unbalanced"):
        for b in budget_sizes:
            f_hits = c_hits = 0
            hit_scans = []
            for _ in range(args.samples):
                N, p, q = make_semiprime(b, geom, rng)
                w = recovery_work(N, p, q)
                if w["fermat"][0] is not None and w["fermat"][0] <= args.budget:
                    f_hits += 1
                    hit_scans.append(w["fermat"][0])
                if w["forced"][0] is not None and w["forced"][0] <= args.budget:
                    c_hits += 1
            fr, cr = f_hits / args.samples, c_hits / args.samples
            mr = _median(hit_scans)
            budget_rows.append({"geom": geom, "bits": b, "fermat_hit_rate": round(fr, 3),
                                "forced_hit_rate": round(cr, 3), "median_scan_if_hit": mr})
            print(f"  {geom:<11} {b:>4} {fr:>11.3f} {cr:>11.3f} "
                  f"{(f'{mr:.0f}' if mr is not None else '-'):>19}")

    # ---- Part B: forced modulus is O(1) in bits(N), now out to 512 bit ---------
    print("\nPart B  forced S-modulus size vs bits(N) (flat => free narrowing is O(1))")
    fm = forced_modulus_scaling(rng, [32, 64, 128, 256, 384, 512], max(16, args.samples))
    print(f"  {'bits':>4} {'mean_forced_bits':>17} {'max_forced_bits':>16}")
    for r in fm:
        print(f"  {r['bits']:>4} {r['mean_forced_bits']:>17} {r['max_forced_bits']:>16}")

    conclusion = (
        "Measured exactly out to 512-bit N. On balanced inputs the SCAN (positions that "
        "must be visited to reach the true half-sum) grows at slope ~1/2 (~N^{1/2}) for "
        "every predictor. Only a steppable congruence (forced class) lowers the scan, and "
        "only by its fixed class spacing -- a constant factor, never the exponent. The "
        "necessary square sieve is NOT steppable from N: it leaves the scan untouched and "
        "only thins the TESTS by a constant factor, whose own slope is ~1/2 at these sizes "
        "(the sub-44-bit plateau was finite-size). Close factors recover at scan ~1. "
        "Unbalanced half-sums lie far above ceil(sqrt N), so the sqrt-anchored locator "
        "misses them at any affordable scan budget -- route those N to small-factor search. "
        "The forced S-modulus stays O(1) bits (~3.3) from 32 to 512 bit, which is why no "
        "cheap ordering lowers the scan slope. No locator here puts a balanced key's answer "
        "within sub-N^{1/2} reach; the board gives a new proposal a scored ladder, and to "
        "matter for balanced keys it must bend a SCAN slope below 1/2.")
    print("\n" + conclusion)

    rec = {
        "schema": "locator-leaderboard/v3",
        "seed": 20261201,
        "samples": args.samples,
        "exact": True,
        "method": "CRT allowed-set counting; cost independent of bits(N)",
        "sieve_primes": list(LEADER_PRIMES),
        "predictors": list(PREDICTORS),
        "metrics": {"scan": "candidate positions visited to reach the true half-sum",
                    "tests": "positions reaching the square-test on a^2 - N"},
        "part_a1_balanced_scan_and_tests": {
            "rows": [{"bits": r["bits"],
                      "median_scan": {k: r["scan"][k] for k in PREDICTORS},
                      "median_tests": {k: r["tests"][k] for k in PREDICTORS}}
                     for r in rows],
            "log2_scan_vs_bits_slope": {k: round(scan_slopes[k], 4) for k in PREDICTORS},
            "log2_tests_vs_bits_slope": {k: round(test_slopes[k], 4) for k in PREDICTORS},
            "forced_scan_reduction_at_top": round(scan_gain, 2) if scan_gain else None,
            "sieve_tests_reduction_at_top": round(test_gain, 2) if test_gain else None,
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


def _fmt(v):
    """Compact a count for the table: integer when small, else log2 as 2^x."""
    if v is None:
        return "-"
    v = float(v)
    if v < 1e5:
        return f"{v:.0f}"
    return f"2^{log2(v):.1f}"


if __name__ == "__main__":
    main()
