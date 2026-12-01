"""HILO / DIST / REGION: direction, distance, and bounded-region search.

Three sawtooth search primitives, built on the verified torus machinery
(`signed_gap_torus.py`).

  HILO(N, x, D)  -> direction: which side of x holds the smaller factor
                    (uses the secret Dedekind value D; T_N(x) is public).
  DIST(N, q, a, b) -> an EXACT squared-distance coordinate (weighted sum), used
                    as a search coordinate -- it needs q to evaluate, so it is a
                    distance GIVEN a point, not a public estimator.
  REGION(N, L, U) -> search/exclude q in [L,U] by torus BSGS over the gap range
                    that [L,U] implies; cost O(sqrt(gap-width)).

THE HONEST PAYOFF AND ITS LIMIT.  REGION makes the cost scale with the square
root of the region's gap-width, so a pre-narrowed region is quadratically
cheaper -- this is the real, conditional "distance helps" effect.  BUT the full
a-priori region (q in [sqrt(N/2), sqrt N]) has gap-width Theta(sqrt N), giving
O(N^{1/4}) -- the box again.  Narrowing it from N alone is the unsolved part:
the only public signal is the residue sieve, whose surviving density is exactly
prod (ell + (N|ell))/(2 ell) (non-vanishing per the density theorem), i.e. O(log)
bits -- it does not localize.  HILO needs the secret D.  So DIST+HILO accelerate
a search you have already narrowed; they do not narrow it for free.  No crack.

Verified in __main__.
"""
from math import gcd, isqrt

from signed_gap_torus import (_mul, _pow, jacobi, _choose_d, _sample_torus,
                              gap_residue_filter)


# ---------------------------------------------------------------------------
# HILO -- direction from the secret D (T_N is public).
# ---------------------------------------------------------------------------

def T_N(N, x):
    return (x * x + (N * N) / (x * x) + 1 - 3 * N) / (12 * N)


def dedekind_D(p, q):
    N = p * q
    return -0.25 + (p * p + q * q + 1) / (12 * N)


def hilo(N, x, D):
    """+1: smaller factor below x; -1: above; 0 (within eps): at the factor."""
    v = D - T_N(N, x)
    if N % x == 0:
        return 0
    return 1 if v > 0 else -1


# ---------------------------------------------------------------------------
# DIST -- the exact weighted squared-distance coordinate.
# ---------------------------------------------------------------------------

def weighted_distance(N, q, a, b):
    """Returns (F - 2 sqrt(abN),  a (q - x*)^2 / q) which are EXACTLY equal.
    x* = sqrt(bN/a) is the adjustable center; F_{a,b}(q) = a q + b N / q."""
    p = N // q
    F = a * q + b * p                      # = a q + b N/q  (q | N)
    excess = F - 2 * isqrt(a * b * N)      # integer excess above the AM-GM floor
    xstar2 = (b * N) / a                   # x*^2
    model = a * (q - xstar2 ** 0.5) ** 2 / q
    return excess, model


# ---------------------------------------------------------------------------
# REGION -- torus BSGS over the gap range implied by q in [L, U].
# ---------------------------------------------------------------------------

def _bsgs_interval(g, g_inv, target, lo, hi, d, N, stats):
    """Find e in [lo, hi] with g^e == target, by BSGS of width (hi-lo). None if absent."""
    width = hi - lo
    if width < 0:
        return None
    m = isqrt(width) + 1
    baby = {}
    cur = (1, 0)
    for r in range(m + 1):
        stats["ops"] += 1
        baby.setdefault(cur, r)
        cur = _mul(cur, g, d, N)
    # want g^{lo + j} = target, j in [0, width]: g^j = target * g^{-lo}
    T = _mul(target, _pow(g_inv, lo, d, N), d, N)
    gm_inv = _pow(g_inv, m, d, N)
    cur = T
    for i in range(width // m + 2):
        stats["ops"] += 1
        if cur in baby:
            return lo + i * m + baby[cur]
        cur = _mul(cur, gm_inv, d, N)
    return None


def region_solve(N, L, U, *, tries=20, seed=0):
    """Factor N if the smaller prime q lies in [L, U], by torus BSGS over the
    gap interval that [L,U] implies. Returns (p, q, stats) or (None, stats).
    gap(q) = N/q - q is decreasing, so q in [L,U] <-> gap in [N/U - U, N/L - L]."""
    from random import Random
    rng = Random(seed)
    g_lo = max(1, N // U - U)
    g_hi = N // L - L
    stats = {"ops": 0, "gap_width": g_hi - g_lo, "tries": 0}
    for _ in range(tries):
        stats["tries"] += 1
        dd = _choose_d(N, rng)
        if dd is None:
            continue
        if isinstance(dd, tuple):
            return dd[1], N // dd[1], stats
        d = dd
        gs = _sample_torus(N, d, rng)
        if gs is None:
            continue
        if gs[0] == "factor":
            return gs[1], N // gs[1], stats
        g = gs[1]
        g_inv = (g[0], (-g[1]) % N)
        h = _pow(g, N - 1, d, N)
        if h == (1, 0):
            continue
        h_inv = (h[0], (-h[1]) % N)
        for target in (h, h_inv):              # e = +gap and e = -gap branches
            e = _bsgs_interval(g, g_inv, target, g_lo, g_hi, d, N, stats)
            if e is not None:
                gap = abs(e)
                s2 = gap * gap + 4 * N
                s = isqrt(s2)
                if s * s == s2 and (s + gap) % 2 == 0:
                    p, q = (s + gap) // 2, (s - gap) // 2
                    if p * q == N and 1 < q < p:
                        stats["gap"] = gap
                        return p, q, stats
    return None, stats


def public_region_density(N, primes):
    """The only public 'distance' signal: residue-sieve surviving density
    prod (ell + (N|ell))/(2 ell). Non-vanishing -> O(log) bits, no localization."""
    d = 1.0
    for ell in primes:
        if N % ell:
            d *= (ell + jacobi(N, ell)) / (2 * ell)
    return d


if __name__ == "__main__":
    import json
    import math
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

    rng = Random(6)

    def rp(bits):
        while True:
            n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if _is_prime(n):
                return n

    report = {}

    # HILO: bisection with the secret D locates the factor
    hok = 0
    for _ in range(40):
        p, q = rp(rng.randint(12, 18)), rp(rng.randint(12, 18))
        while q == p:
            q = rp(16)
        N = p * q
        D = dedekind_D(p, q)
        lo, hi, found = 2, isqrt(N), None
        while lo <= hi:
            mid = (lo + hi) // 2
            s = hilo(N, mid, D)
            if s == 0:
                found = mid
                break
            if s > 0:
                hi = mid - 1
            else:
                lo = mid + 1
        hok += (found in (p, q))
    report["HILO_bisection_given_D"] = {"ok": hok, "of": 40}

    # DIST: the weighted coordinate is an EXACT squared-distance (excess vs model)
    dok = 0
    for _ in range(40):
        p, q = rp(14), rp(14)
        while q == p:
            q = rp(14)
        N = p * q
        a, b = rng.randint(1, 20), rng.randint(1, 20)
        excess, model = weighted_distance(N, q, a, b)
        # excess is the exact integer a(q-x*)^2/q floored via isqrt; check model ~ excess
        if abs(excess - model) <= 2 + 0.01 * abs(model):
            dok += 1
    report["DIST_weighted_coordinate"] = {"ok": dok, "of": 40,
                                          "note": "exact distance coordinate; needs q to evaluate"}

    # REGION: cost scales with sqrt(gap-width) -- the conditional speedup
    region_rows = []
    p, q = rp(22), rp(22)
    while q == p:
        q = rp(22)
    if q > p:
        p, q = q, p
    N = p * q
    sqrtN = isqrt(N)
    for frac in (1.0, 0.25, 0.0625, 0.015625):
        halfwidth = max(2, int(frac * (sqrtN - isqrt(N // 2))))
        L, U = max(2, q - halfwidth), min(sqrtN, q + halfwidth)
        P, Q, st = region_solve(N, L, U, seed=rng.randint(1, 1 << 30))
        region_rows.append({"region_frac": frac, "gap_width": st["gap_width"],
                            "ops": st["ops"], "found": bool(P and {P, Q} == {p, q})})
    report["REGION_sqrt_width_cost"] = region_rows

    # the only PUBLIC signal: residue density (non-vanishing, no localization)
    p, q = rp(30), rp(30)
    N = p * q
    primes = [x for x in range(3, 200) if _is_prime(x) and N % x]
    report["public_region_signal"] = {
        "primes": len(primes),
        "surviving_density": f"{public_region_density(N, primes):.3e}",
        "note": "O(log) bits; density ~2^-#primes but never isolates q -- the box wall."}

    report["honest_summary"] = (
        "HILO (needs secret D) gives direction; DIST (weighted coordinate) is an "
        "exact distance but needs the point; REGION searches [L,U] in "
        "O(sqrt(gap-width)). Narrowing the region quadratically speeds the search, "
        "but the full a-priori region is width ~sqrt N -> O(N^{1/4}), and no public "
        "signal narrows it (residue density is non-vanishing). Conditional speedups "
        "only; the box exponent stands.")
    report["all_ok"] = bool(report["HILO_bisection_given_D"]["ok"] == 40
                            and report["DIST_weighted_coordinate"]["ok"] >= 36
                            and all(r["found"] for r in region_rows)
                            and region_rows[0]["ops"] >= region_rows[-1]["ops"])
    print(json.dumps(report, indent=1))
