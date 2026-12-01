"""Order-finding deterministic factoring: the route below the N^{1/4} box.

The deterministic factoring record is Harvey's **N^{1/5}** (arXiv:2010.05450,
Math. Comp. 90, 2021), built on Hittmeir's order-finding lemma (arXiv:1608.08766)
and Lehman (1974). It sits below the classical N^{1/4} box (Pollard-Strassen /
the 2-D sawtooth of `fast_comparator.py`) -- but it is a **single GLOBAL sweep**
over the whole N^{2/5}-size candidate set, not a localizable "is p>R?" hilo
comparator, and it is still fully exponential (~2^186 at 928 bits, vs GNFS 2^83),
so it does NOT crack RSA-280.

Two pieces, both standard:

1. ORDER FINDING (Hittmeir Prop. 2.7 / Harvey Prop 2.7). Given N and a bound D,
   output exactly one of: an alpha with ord_N(alpha) > D; a nontrivial factor; or
   "prime". Engine: the gcd(alpha^k - alpha^j, N) collision -- a match that holds
   only mod p (not mod N) yields gcd = p. BSGS does it in O(sqrt D).

2. HARVEY'S ASSEMBLY (Alg 4.1-4.3). Lehman: for balanced N=pq there are a,b>=1
   with ab<=r and u=aq+bp in a short interval just above sqrt(4abN). The key
   identity (p-1 | aN+b - (aq+bp)) gives
            alpha^{aq+bp} == alpha^{aN+b}  (mod p),
   whose right side is computable from N alone. A baby/giant split of Lehman's
   interval, carried inside the exponent, turns the whole thing into ONE product
   tree f(x)=prod(x - v_h) multipoint-evaluated at the m points alpha^i, with
   gcd(f(alpha^i), N) = p at the genuine (mod-p-only) collision.

HONEST SCOPE. This toy uses naive O(n^2) polynomial multiply and O(nm) Horner
evaluation, so its WALL-CLOCK scales ~N^{2/5}, NOT N^{1/5}. The exponent-1/5
claim is about the *operation count*, which an FFT-based product tree + Bluestein
multipoint evaluation over Z/NZ would realize; that single fast-poly piece is the
only genuinely hard part. We therefore MEASURE the candidate work s+m (the
quantity the FFT turns into time) and show its exponent ~0.2, far below the
brute-Lehman candidate count ~N^{0.4} -- the global square-root speedup, visible.

Verified in __main__: correctness on random balanced semiprimes, and the
s+m exponent measurement.
"""
import math
from math import gcd, isqrt


def _isqrt_ceil(x):
    r = isqrt(x)
    return r if r * r == x else r + 1


def _is_square(x):
    if x < 0:
        return None
    r = isqrt(x)
    return r if r * r == x else None


def _prime_factors(n):
    f, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            f.add(d)
            n //= d
        d += 1
    if n > 1:
        f.add(n)
    return f


# ---------------------------------------------------------------------------
# 1. Order finding (Hittmeir / Sutherland BSGS): order<=D, a factor, or "big".
# ---------------------------------------------------------------------------

def bsgs_order_or_big(alpha, N, D):
    """('ord', t): ord_N(alpha)=t<=D; ('factor', g); or ('big', None) if >D.

    Baby-step/giant-step in O(sqrt D): the minimal t>0 with alpha^t == 1 mod N.
    """
    g = gcd(alpha, N)
    if 1 < g < N:
        return ("factor", g)
    if g != 1:
        return ("big", None)
    s = isqrt(D) + 1
    baby = {}
    cur = 1
    for j in range(s):                     # baby steps alpha^0 .. alpha^{s-1}
        baby.setdefault(cur, j)
        cur = cur * alpha % N
    a_s = pow(alpha, s, N)
    try:
        a_s_inv = pow(a_s, -1, N)
    except ValueError:
        return ("factor", gcd(a_s, N))
    cur = 1                                # giant steps alpha^{-i s}
    best = None
    for i in range(s + 1):
        if cur in baby:
            t = i * s - baby[cur]
            if t > 0 and (best is None or t < best):
                best = t
        cur = cur * a_s_inv % N
    if best is not None and best <= D:
        return ("ord", best)
    return ("big", None)


def large_order_element(N, D, amax=2000):
    """('element', alpha) with ord_N(alpha)>D, or ('factor', g), or ('fail',)."""
    for alpha in range(2, amax):
        kind, val = bsgs_order_or_big(alpha, N, D)
        if kind == "factor":
            return ("factor", val)
        if kind == "big":
            return ("element", alpha)
        # order t<=D found: Hittmeir peel -- gcd(alpha^{t/ell}-1, N) for ell | t
        for ell in _prime_factors(val):
            h = gcd((pow(alpha, val // ell, N) - 1) % N, N)
            if 1 < h < N:
                return ("factor", h)
    return ("fail", None)


# ---------------------------------------------------------------------------
# 2. Lehman recovery (Lemma 3.1) and the global sweep (Alg 4.1-4.3).
# ---------------------------------------------------------------------------

def recover_from_u(N, a, b, u):
    """Given u = aq+bp, recover (p,q) via y^2 - u y + abN (Lemma 3.1)."""
    r = _is_square(u * u - 4 * a * b * N)
    if r is None:
        return None
    for root in ((u + r) // 2, (u - r) // 2):
        for coef in (a, b):
            if root > 0 and root % coef == 0:
                cand = root // coef
                if cand > 1 and N % cand == 0:
                    return (cand, N // cand)
    for root in ((u + r) // 2, (u - r) // 2):
        h = gcd(root % N, N)
        if 1 < h < N:
            return (h, N // h)
    return None


def _poly_mul(A, B, N):
    C = [0] * (len(A) + len(B) - 1)
    for i, x in enumerate(A):
        if x:
            for k, y in enumerate(B):
                C[i + k] = (C[i + k] + x * y) % N
    return C


def _product_tree(vs, N):
    """f(x) = prod_h (x - v_h) mod N (naive; FFT product tree in the real algo)."""
    polys = [[(-v) % N, 1] for v in vs]
    while len(polys) > 1:
        polys = [_poly_mul(polys[i], polys[i + 1], N) if i + 1 < len(polys)
                 else polys[i] for i in range(0, len(polys), 2)]
    return polys[0]


def _algo41(N, powers, vs):
    """Collision via product tree + multipoint eval + gcd (Alg 4.1)."""
    f = _product_tree(vs, N)
    for x in powers:                       # evaluate f at each alpha^i (Horner)
        val = 0
        for c in reversed(f):
            val = (val * x + c) % N
        h = gcd(val, N)
        if h == 1:
            continue
        if 1 < h < N:
            return (h, N // h)
        if h == N:                         # gcd=N: rescan individual v_h - x
            for v in vs:
                hh = gcd((v - x) % N, N)
                if 1 < hh < N:
                    return (hh, N // hh)
    return None


def harvey_search(N, alpha, m, r, stats=None):
    """The single global sweep (Alg 4.2): returns (p,q) or None."""
    # Step 1: powers alpha^i, i<m; gcd(alpha^i-1,N) catches ord_p(alpha)<m
    powers = [1] * m
    cur = 1
    for i in range(m):
        powers[i] = cur
        if i and 1 < gcd((cur - 1) % N, N) < N:
            h = gcd((cur - 1) % N, N)
            return (h, N // h)
        cur = cur * alpha % N
    pow_index = {}
    for i, x in enumerate(powers):
        pow_index.setdefault(x, i)
    try:
        alpha_inv_m = pow(pow(alpha, m, N), -1, N)
    except ValueError:
        h = gcd(pow(alpha, m, N), N)
        return (h, N // h) if 1 < h < N else None

    # Step 2: enumerate (a,b) with ab<=r; build candidates v_{a,b,j}
    cands = []
    for a in range(1, r + 1):
        for b in range(1, r // a + 1):
            ab = a * b
            s4 = _isqrt_ceil(4 * ab * N)
            e = a * N + b - s4
            t_ab = pow(alpha, e, N) if e >= 0 else pow(pow(alpha, -e, N), -1, N)
            jmax = int(math.isqrt(N) / (4.0 * r * m * math.sqrt(ab))) + 1
            v = t_ab
            for j in range(jmax):
                cands.append((v, a, b, j))
                v = v * alpha_inv_m % N
    if stats is not None:
        stats["s"] = len(cands)
        stats["m"] = m

    # Step 3: exact mod-N matches v == alpha^i -> test via Lemma 3.1
    leftover = []
    for (v, a, b, j) in cands:
        i = pow_index.get(v)
        if i is not None:
            u = i + j * m + _isqrt_ceil(4 * a * b * N)
            rec = recover_from_u(N, a, b, u)
            if rec:
                return rec
        else:
            leftover.append(v)

    # Step 4: the mod-p-only collision via Alg 4.1
    if leftover:
        return _algo41(N, powers, leftover)
    return None


# ---------------------------------------------------------------------------
# Driver (Alg 4.3).
# ---------------------------------------------------------------------------

def _strip_small(N, M):
    d = 2
    while d <= M and d * d <= N:
        if N % d == 0:
            return d, N // d
        d += 1
    return None


def factor_semiprime(N, stats=None):
    """Harvey's N^{1/5} assembly. Returns (p,q) or None (prime / out of toy range)."""
    L = max(2.0, math.log(N))
    r = max(1, math.ceil(N ** 0.2 / L ** 0.8))
    m = max(1, math.ceil(N ** 0.2 * L ** 1.2))
    D = math.ceil(N ** 0.4)
    M = math.ceil((N / r) ** 0.5)
    sm = _strip_small(N, M)                # Step 2 (Strassen Prop 2.5 stand-in)
    if sm:
        return sm
    res = large_order_element(N, D)        # Step 3
    if res[0] == "factor":
        g = res[1]
        return (g, N // g)
    if res[0] == "fail":
        return None
    return harvey_search(N, res[1], m, r, stats=stats)   # Step 4


# ---------------------------------------------------------------------------
# Verification + exponent measurement.
# ---------------------------------------------------------------------------

def _sieve(lo, hi):
    return [n for n in range(max(2, lo), hi)
            if all(n % p for p in range(2, isqrt(n) + 1))]


if __name__ == "__main__":
    import json
    from random import Random

    rng = Random(1)
    report = {}

    # (1) correctness on random balanced semiprimes
    ok = tot = 0
    fails = []
    for _ in range(40):
        bits = rng.randint(10, 22)
        lo = 1 << (bits // 2)
        ps = _sieve(lo, lo * 2)
        if len(ps) < 2:
            continue
        p, q = rng.sample(ps, 2)
        N = p * q
        tot += 1
        res = factor_semiprime(N)
        if res and set(res) == {p, q}:
            ok += 1
        else:
            fails.append({"N": N, "p": p, "q": q, "got": res})
    report["correctness"] = {"ok": ok, "total": tot, "fails": fails[:3]}

    # (2) scaling of candidate work s+m vs N (the FFT-time quantity)
    xs, ys = [], []
    rows = []
    for tb in range(16, 44, 4):
        half = tb // 2
        ps = _sieve(1 << (half - 1), 1 << half)
        if len(ps) < 2:
            continue
        samples = []
        for _ in range(6):
            p, q = rng.sample(ps, 2)
            st = {}
            factor_semiprime(p * q, stats=st)
            if "s" in st:
                samples.append(st["s"] + st["m"])
        if not samples:
            continue
        w = sum(samples) / len(samples)
        Nrep = 1 << tb
        xs.append(math.log(Nrep))
        ys.append(math.log(w))
        rows.append({"bits": tb, "mean_s_plus_m": round(w, 1),
                     "N^0.2": round(Nrep ** 0.2, 1), "N^0.4": round(Nrep ** 0.4, 1)})
    slope = None
    if len(xs) >= 2:
        n = len(xs)
        sx, sy = sum(xs), sum(ys)
        sxx = sum(a * a for a in xs)
        sxy = sum(a * b for a, b in zip(xs, ys))
        slope = (n * sxy - sx * sy) / (n * sxx - sx * sx)
    report["candidate_work"] = {"rows": rows,
                                "measured_exponent": round(slope, 3) if slope else None,
                                "theory": 0.2, "brute_lehman_exponent": 0.4}
    report["all_ok"] = ok == tot and slope is not None and slope < 0.33
    print(json.dumps(report, indent=1))
