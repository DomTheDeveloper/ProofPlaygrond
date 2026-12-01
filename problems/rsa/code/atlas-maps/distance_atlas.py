"""DIST: public-only certified exclusion regions, the atlas, and the covering wall.

For a semiprime N=pq and positive integers a,b, the weighted factor sum
F(q)=a q + b N/q is convex with minimum 2 sqrt(abN) at q* = sqrt(bN/a). At any
DIVISOR q, F(q)=aq+bp is an INTEGER >= 2 sqrt(abN), hence >= c := ceil(2 sqrt(abN)).
There are no integers in [2 sqrt(abN), c), so no divisor q can have F(q) < c.
Solving a q^2 - c q + bN < 0 gives the open interval

        ( (c - sqrt D)/(2a),  (c + sqrt D)/(2a) ),   D = c^2 - 4abN >= 0,

which therefore contains NO divisor of N. This is an EXACT, public-only
(no secret factor) exclusion certificate, computable in O(log N). Each interval
is centered at q* = sqrt(bN/a) and has width ~ sqrt(D)/a = O(N^{1/4}).

An ATLAS of many (a,b) places these O(N^{1/4})-wide forbidden intervals across the
factor domain q in [sqrt(N/2), sqrt N]. Work can be shared: pairs with equal
product ab share c and D (one sqrt serves them all).

THE HONEST COVERING WALL. The domain has width Theta(sqrt N); each interval has
width O(N^{1/4}); so covering a constant fraction needs Omega(N^{1/4}) intervals
-- the box wall -- no matter how cleverly tangents are chosen (a covering lower
bound, not an optimization we failed to find). Adaptive overlap and shared-ab
work are CONSTANT/log-factor efficiencies, not an exponent. DIST excludes genuine
regions with public arithmetic (verified: it never excludes the true factor), but
cannot cover the domain below N^{1/4}. Given a region already narrowed below
N^{1/4}, Coppersmith's lattice finishes in poly time -- obtaining that region is
the unsolved step. No RSA-280 factor.

Verified in __main__.
"""
from math import gcd, isqrt


def _ceil_2sqrt(abn):
    """ceil(2 sqrt(abn)) via exact integer sqrt of 4*abn."""
    r = isqrt(4 * abn)
    return r if r * r == 4 * abn else r + 1


def exclusion_range(N, a, b):
    """Inclusive integer range [lo,hi] of q-values with no divisor (or None).

    q is excluded iff a q^2 - c q + b N < 0, c = ceil(2 sqrt(abN))."""
    abn = a * b * N
    c = _ceil_2sqrt(abn)
    D = c * c - 4 * abn
    if D <= 0:
        return None
    sq = isqrt(D)

    def f(q):
        return a * q * q - c * q + b * N

    lo = (c - sq) // (2 * a) - 2
    hi = (c + sq) // (2 * a) + 2
    while lo <= hi and f(lo) >= 0:
        lo += 1
    while hi >= lo and f(hi) >= 0:
        hi -= 1
    if lo > hi:
        return None
    return (lo, hi)


def atlas(N, B, *, lo_dom=None, hi_dom=None):
    """All exclusion ranges from coprime (a,b), b<=B, b<=a<=2b, clipped to the
    factor domain. Returns a merged, disjoint list of covered integer ranges and
    stats (incl. the shared-ab work-sharing count)."""
    if lo_dom is None:
        lo_dom = isqrt(N // 2) + 1
    if hi_dom is None:
        hi_dom = isqrt(N)
    ranges = []
    ab_seen = {}
    sqrt_calls = 0
    for b in range(1, B + 1):
        for a in range(b, 2 * b + 1):
            if gcd(a, b) != 1:
                continue
            key = a * b
            if key not in ab_seen:                 # one sqrt per distinct ab
                ab_seen[key] = True
                sqrt_calls += 1
            r = exclusion_range(N, a, b)
            if r is None:
                continue
            lo = max(r[0], lo_dom)
            hi = min(r[1], hi_dom)
            if lo <= hi:
                ranges.append((lo, hi))
    # merge overlapping ranges -> disjoint union
    ranges.sort()
    merged = []
    for lo, hi in ranges:
        if merged and lo <= merged[-1][1] + 1:
            merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
        else:
            merged.append((lo, hi))
    covered = sum(hi - lo + 1 for lo, hi in merged)
    return {"merged": merged, "covered": covered, "n_intervals": len(ranges),
            "distinct_ab": len(ab_seen), "sqrt_calls": sqrt_calls,
            "domain": (lo_dom, hi_dom), "domain_size": hi_dom - lo_dom + 1}


if __name__ == "__main__":
    import json
    from random import Random

    def _is_prime(n):
        if n < 2:
            return False
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if n % p == 0:
                return n == p
        d, s = n - 1, 0
        while d % 2 == 0:
            d //= 2
            s += 1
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

    rng = Random(8)

    def rp(bits):
        while True:
            n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if _is_prime(n):
                return n

    report = {}

    # (1) CORRECTNESS + SAFETY: excluded ranges contain no divisor, and NEVER the
    # true factor. (A wrong exclusion of q would be a fatal bug.)
    bad_divisor = bad_true = checks = 0
    for _ in range(300):
        p, q = rp(rng.randint(10, 16)), rp(rng.randint(10, 16))
        while q == p:
            q = rp(14)
        if q > p:
            p, q = q, p
        N = p * q
        divisors = {q, p}
        for b in range(1, 12):
            for a in range(b, 2 * b + 1):
                if gcd(a, b) != 1:
                    continue
                r = exclusion_range(N, a, b)
                if r is None:
                    continue
                checks += 1
                lo, hi = r
                # no divisor of N in [lo,hi]
                if any(lo <= dd <= hi for dd in divisors):
                    bad_divisor += 1
                # verify by brute for the small prime q specifically
                if lo <= q <= hi:
                    bad_true += 1
    report["certificate_safety"] = {"ranges_checked": checks,
                                     "excluded_a_true_divisor": bad_divisor,
                                     "excluded_the_secret_q": bad_true,
                                     "safe": bad_divisor == 0 and bad_true == 0}

    # (2) interval WIDTH ~ N^{1/4}
    width_rows = []
    for nb in (40, 56, 72, 88):
        p, q = rp(nb // 2), rp(nb // 2)
        N = p * q
        widths = []
        for b in range(1, 40):
            for a in range(b, 2 * b + 1):
                if gcd(a, b) != 1:
                    continue
                r = exclusion_range(N, a, b)
                if r:
                    widths.append(r[1] - r[0] + 1)
        widths.sort()
        width_rows.append({"N_bits": N.bit_length(),
                           "median_width_bits": round((widths[len(widths) // 2]).bit_length(), 1),
                           "~N^1/4_bits": round(N.bit_length() / 4, 1)})
    report["interval_width_is_N^1/4"] = width_rows

    # (3) COVERAGE vs #intervals -> the covering wall
    p, q = rp(32), rp(32)
    N = p * q
    cov_rows = []
    for B in (16, 64, 256, 1024):
        A = atlas(N, B)
        frac = A["covered"] / A["domain_size"]
        cov_rows.append({"B": B, "intervals": A["n_intervals"],
                         "distinct_ab_sqrt_calls": A["sqrt_calls"],
                         "fraction_of_domain_covered": f"{frac:.3e}"})
    report["coverage_vs_intervals"] = cov_rows
    report["covering_wall"] = {
        "full_coverage_needs_~N^1/4_intervals": 1 << (N.bit_length() // 4),
        "note": ("Each interval ~N^{1/4} wide; domain ~sqrt(N). Covering a constant "
                 "fraction needs Omega(N^{1/4}) intervals -- a covering LOWER BOUND, "
                 "not a missed optimization. Shared-ab cuts sqrt() calls "
                 "(distinct_ab << intervals): a constant-factor win only.")}

    # (4) RSA-scale demo: 928-bit N, atlas coverage is a vanishing fraction
    p, q = rp(464), rp(464)
    Nbig = p * q
    import time
    t0 = time.perf_counter()
    A = atlas(Nbig, 128)
    dt = time.perf_counter() - t0
    report["rsa_scale_demo"] = {
        "N_bits": Nbig.bit_length(), "intervals": A["n_intervals"],
        "excluded_integers_log2": A["covered"].bit_length() if A["covered"] else 0,
        "domain_log2": A["domain_size"].bit_length(),
        "fraction_log2": (A["covered"].bit_length() - A["domain_size"].bit_length()) if A["covered"] else None,
        "seconds": round(dt, 3),
        "note": "excludes a real region with public arithmetic only, but a ~2^-220 "
                "fraction of the domain -- vanishing; full coverage is N^{1/4}."}

    report["honest_summary"] = (
        "DIST exclusion certificates are exact, public-only, O(log N), and SAFE "
        "(never exclude the true factor). The atlas excludes genuine regions, but "
        "each is ~N^{1/4} wide and the domain is ~sqrt(N), so covering it needs "
        "~N^{1/4} intervals -- the box wall. Adaptive overlap / shared-ab are "
        "constant-factor efficiencies. Given a sub-N^{1/4} region, Coppersmith "
        "finishes; obtaining it is the unsolved step. RSA-280 stands.")
    report["all_ok"] = bool(report["certificate_safety"]["safe"]
                            and all(abs(w["median_width_bits"] - w["~N^1/4_bits"]) < 6
                                    for w in width_rows))
    print(json.dumps(report, indent=1))
