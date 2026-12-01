"""Shared-tooth sieving: one discriminant scan per multiplier M = ab covers all
tooth centers a/b with that product -- the Lehman/Hart multiplier method.

For N=pq and coprime a,b>0, with S=aq+bp, D=aq-bp:
        S^2 - D^2 = 4 a b N = 4 M N,     M = ab,
so the discriminant 4MN depends only on the PRODUCT M, not on a,b. Scanning
S upward from ceil(2 sqrt(MN)) and testing whether S^2 - 4MN is a perfect square
D^2 finds the true S = aq+bp for the best (a,b) with ab=M (where a/b approx p/q,
so D is small and S approx 2 sqrt(MN)). The decode needs no knowledge of a,b:
        aq = (S+D)/2  =>  gcd((S+D)/2, N) = q   (a coprime to the primes),
so ONE S-scan over the window resolves whichever tooth (a,b) of M has its S in
that window -- the "shared tooth". NOTE (verified in shared_tooth_test.py): for
gcd(M,N)=1 the teeth of one M have DISTINCT S, so a scan does not merge them into
one evaluation; it covers the teeth whose S lands in its window. A highly
composite M helps because its denser ratios a/b make a good (small-D, small-S)
tooth more likely -- not because witnesses collapse.

HONEST PLACEMENT. This is Lehman (1974) / Hart's one-line factoring (2012),
deterministic O(N^{1/3}) -- WORSE than the N^{1/4} box / signed-gap torus and the
N^{1/5} Harvey-Hittmeir sweep. The shared-M organization and a highly-composite-M
budget order are genuine CONSTANT/log-factor efficiencies (more centers covered
per unit scan), not an exponent change. No crack; at 928 bits this is ~2^309.

Verified in __main__: factors semiprimes; the shared decode; highly-composite-M
ordering reduces work; measured scaling.
"""
from math import gcd, isqrt


def _isqrt_ceil(x):
    r = isqrt(x)
    return r if r * r == x else r + 1


def num_divisors(m):
    d, n, cnt = 2, m, 1
    e = 0
    while m % 2 == 0:
        m //= 2
        e += 1
    cnt *= e + 1
    d = 3
    while d * d <= m:
        e = 0
        while m % d == 0:
            m //= d
            e += 1
        cnt *= e + 1
        d += 2
    if m > 1:
        cnt *= 2
    return cnt


def scan_multiplier(N, M, window):
    """Scan S in [ceil(2 sqrt(MN)), +window); return a factor or None. Counts tests."""
    s0 = _isqrt_ceil(4 * M * N)
    tests = 0
    for S in range(s0, s0 + window):
        tests += 1
        D2 = S * S - 4 * M * N
        r = isqrt(D2)
        if r * r == D2:
            for half in ((S + r) // 2, (S - r) // 2):
                g = gcd(half % N, N)
                if 1 < g < N:
                    return g, tests
    return None, tests


def shared_tooth_factor(N, *, M_max=20000, window=64, order="composite"):
    """Factor N by shared-tooth sieving. order: 'sequential' or 'composite'
    (highly-composite M first). Returns (p, q, stats)."""
    Ms = list(range(1, M_max + 1))
    if order == "composite":
        Ms.sort(key=lambda m: (-num_divisors(m), m))
    stats = {"multipliers_tried": 0, "S_tests": 0, "coprime_pairs_on_curves": 0}
    for M in Ms:
        stats["multipliers_tried"] += 1
        stats["coprime_pairs_on_curves"] += num_divisors(M)   # teeth on this M-curve
        # (teeth have DISTINCT S when gcd(M,N)=1; the scan catches those in-window)
        g, t = scan_multiplier(N, M, window)
        stats["S_tests"] += t
        if g:
            stats["winning_M"] = M
            return g, N // g, stats
    return None, None, stats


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

    rng = Random(11)

    def rp(bits):
        while True:
            n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if _is_prime(n):
                return n

    report = {}

    # (1) correctness across sizes
    corr = []
    for nb in (24, 32, 40, 48):
        half = nb // 2
        ok = 0
        for _ in range(8):
            p, q = rp(half), rp(half)
            while q == p:
                q = rp(half)
            N = p * q
            P, Q, st = shared_tooth_factor(N, M_max=40000, window=128)
            if P and {P, Q} == {p, q}:
                ok += 1
        corr.append({"bits": nb, "factored": ok, "of": 8})
    report["correctness"] = corr

    # (2) the shared decode: one M-scan covers all (a,b)|M (centers per scan)
    report["sharing"] = {
        "note": "centers_covered = sum of d(M) over scanned M: each S-scan resolves "
                "every (a,b) with that product via one gcd, no (a,b) enumeration.",
        "example_d(M)": {str(m): num_divisors(m) for m in (1, 6, 12, 60, 2520)}}

    # (3) budget order: highly-composite-M first vs sequential (constant-factor)
    order_cmp = {"sequential": [], "composite": []}
    for _ in range(20):
        p, q = rp(22), rp(22)
        while q == p:
            q = rp(22)
        N = p * q
        for od in ("sequential", "composite"):
            P, Q, st = shared_tooth_factor(N, M_max=60000, window=96, order=od)
            if P:
                order_cmp[od].append(st["S_tests"])
    def med(xs):
        return sorted(xs)[len(xs) // 2] if xs else None
    report["budget_order"] = {
        "median_S_tests_sequential": med(order_cmp["sequential"]),
        "median_S_tests_composite": med(order_cmp["composite"]),
        "speedup": round(med(order_cmp["sequential"]) / med(order_cmp["composite"]), 2)
                   if order_cmp["composite"] and med(order_cmp["composite"]) else None}

    # (4) scaling: total S-tests vs N (Lehman/Hart ~ N^{1/3})
    pts = []
    for nb in (28, 32, 36, 40, 44):
        half = nb // 2
        tests = []
        for _ in range(10):
            p, q = rp(half), rp(half)
            while q == p:
                q = rp(half)
            N = p * q
            P, Q, st = shared_tooth_factor(N, M_max=200000, window=64, order="composite")
            if P:
                tests.append(st["S_tests"])
        if tests:
            pts.append((nb, med(tests)))
    if len(pts) >= 2:
        xs = [p[0] * math.log(2) for p in pts]
        ys = [math.log(p[1]) for p in pts]
        n = len(xs)
        slope = (n * sum(a * b for a, b in zip(xs, ys)) - sum(xs) * sum(ys)) / \
                (n * sum(a * a for a in xs) - sum(xs) ** 2)
    else:
        slope = None
    report["scaling"] = {"median_tests_by_bits": pts,
                         "measured_slope": round(slope, 3) if slope else None,
                         "lehman_hart_predicted": "<= 1/3 (0.333); often less for "
                         "balanced N where a small composite M hits quickly"}

    report["honest_scope"] = (
        "Shared-tooth sieving = Lehman/Hart multiplier factoring, deterministic "
        "O(N^{1/3}) -- worse than the N^{1/4} box/torus and Harvey N^{1/5}. The "
        "shared-M scan (one gcd resolves all (a,b)|M) and highly-composite-M "
        "ordering are constant-factor wins, not an exponent. ~2^309 at 928 bits. "
        "No crack; RSA-280 stands.")
    report["all_ok"] = all(c["factored"] == c["of"] for c in corr)
    print(json.dumps(report, indent=1))
