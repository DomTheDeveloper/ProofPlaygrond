"""Sublinear-time collision product over a compressed (arithmetic-progression)
accepted set -- the o(C)-time step for the implicit route in
papers/sieve-barriers/ROUTE-PAST-ONE-FIFTH.md.

hh_compressed streams prod_{k}(G - alpha^k) in O(block) memory but O(C) time
(one modmul per accepted index). When the accepted indices form an arithmetic
progression k = k0 + d*j, j in [0,C), the terms alpha^k = (alpha^{k0}) *
(alpha^d)^j form a geometric progression, and the whole product

    P = prod_{j=0}^{C-1} ( G - c * beta^j )  mod N,   c = alpha^{k0}, beta = alpha^d,

is computable in O~(sqrt C) big-integer multiplications by the same
rectangular-block multipoint-evaluation technique used by order_guard in
hh_collision: split j = a*s + b with s ~ sqrt C, build f(X) = prod_b (X - c*beta^b)
once (degree s), and evaluate it at the s geometric points G*beta^{-a*s}, since

    prod_b ( G - c*beta^{a*s+b} ) = beta^{a*s*s} * f( G * beta^{-a*s} ).

gcd(P, N) exposes a factor p exactly when some term vanishes mod p (a mod-p
collision), as in the existing collision stage.

COST (hard requirement): P costs O~(sqrt C) modular multiplications of b-bit
integers, i.e. O~(sqrt C * b^2) bit operations with schoolbook mults. For an
accepted set of size C = N^delta this is N^{delta/2} * poly(b) -- still
EXPONENTIAL in b, not polynomial. So this is a genuine time improvement over the
O(C) streaming (sqrt C vs C) but NOT a poly(b) L -> R-minus-L0 crossing; the
sqrt-C line is the cost-claim line to audit. Reuses hh_collision's proven product/eval
trees. Pure standard library plus hh_collision.
"""
from math import gcd, isqrt
from time import perf_counter

from hh_collision import _product_tree, _evaluate


def collision_product_explicit(G, c, beta, C, N):
    """prod_{j=0}^{C-1} (G - c*beta^j) mod N, directly: O(C) modmuls."""
    prod, term = 1, c % N
    for _ in range(C):
        prod = prod * ((G - term) % N) % N
        term = term * beta % N
    return prod


def collision_product_sublinear(G, c, beta, C, N):
    """Same product in O~(sqrt C) modmuls via block multipoint evaluation.

    Requires gcd(beta, N) = 1; a non-invertible beta is itself a factor (the
    caller checks). Returns the product mod N.
    """
    if C <= 0:
        return 1
    s = isqrt(C)
    if s < 1:
        s = 1
    blocks = C // s
    tail = C - blocks * s
    result = 1
    if blocks > 0:
        beta_b = [c * pow(beta, b, N) % N for b in range(s)]     # roots c*beta^b
        f = _product_tree(beta_b, N)[-1][0]                      # f(X)=prod_b (X-c beta^b)
        inv_beta_s = pow(pow(beta, s, N), -1, N)                 # beta^{-s}
        points, pt = [], G % N
        for _a in range(blocks):
            points.append(pt)
            pt = pt * inv_beta_s % N                             # G*beta^{-a s}
        vals = _evaluate(f, points, N)                           # f at the geometric points
        # prod_a beta^{a s^2} * f(G beta^{-a s})
        beta_s2 = pow(beta, s * s, N)
        weight = 1
        for a in range(blocks):
            result = result * (vals[a] * weight % N) % N
            weight = weight * beta_s2 % N
    # tail: the last `tail` positions j = blocks*s .. C-1, done directly (< sqrt C)
    term = c * pow(beta, blocks * s, N) % N
    for _ in range(tail):
        result = result * ((G - term) % N) % N
        term = term * beta % N
    return result % N


def verify(trials=200):
    """fast == explicit on random progressions."""
    import random
    rng = random.Random(2024)
    ok = 0
    for _ in range(trials):
        N = rng.randrange(10**6, 10**9) | 1
        G = rng.randrange(N)
        beta = rng.randrange(2, N)
        if gcd(beta, N) != 1:
            continue
        c = rng.randrange(1, N)
        C = rng.randrange(1, 2000)
        if collision_product_explicit(G, c, beta, C, N) != collision_product_sublinear(G, c, beta, C, N):
            return {"status": "MISMATCH", "case": (N, G, c, beta, C)}
        ok += 1
    return {"status": "fast == explicit", "verified_cases": ok}


def timing():
    """Wall time of explicit O(C) vs sublinear O~(sqrt C) for growing C."""
    N = (1000003 * 99990001)
    beta, c, G = 2, 3, 123456789 % N
    rows = []
    for C in (1000, 10000, 100000, 1000000):
        t = perf_counter(); pe = collision_product_explicit(G, c, beta, C, N); te = perf_counter() - t
        t = perf_counter(); ps = collision_product_sublinear(G, c, beta, C, N); ts = perf_counter() - t
        assert pe == ps
        rows.append({"C": C, "explicit_seconds": round(te, 4), "sublinear_seconds": round(ts, 4),
                     "speedup": round(te / ts, 1) if ts else None})
    return rows


if __name__ == "__main__":
    import json
    print(json.dumps({"verify": verify(), "timing": timing(),
                      "cost": "P costs O~(sqrt C) modmuls = O~(sqrt C * b^2) bits; "
                              "C=N^delta => N^{delta/2}*poly(b), EXPONENTIAL in b, "
                              "not a poly(b) crossing (sqrt-C line is the cost claim)"}, indent=2))
