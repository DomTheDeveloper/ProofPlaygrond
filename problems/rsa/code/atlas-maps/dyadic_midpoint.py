"""2-adic square-root-class midpoint factorization (Steinfeld-Zheng / Hittmeir).

Grounded in lean/projects/factor-midpoint-search/FactorMidpointSearch.lean. For an
odd semiprime N = p*q with p < q, the midpoint a = (p+q)/2 and half-gap d = (p-q)/2
satisfy a*a = N + d*d. Writing d = 2^t * u, we get a*a ≡ N (mod 2^{2t}), so a lies in
one of the (at most four) square-root classes of N modulo M = 2^{2t}. Enumerating t
and lifting those roots one bit at a time jumps straight to O(bits) residue classes
instead of scanning the half-sum interval -- it is exact (every hit is verified by
a*a - d*d = N) and runs in polynomial time whenever the ODD PART of (p+q) or of
(p-q) is small (<= ~N^{1/4} times a polynomial). This strictly generalizes Fermat
(the t=0, a near sqrt(N) case). A generic balanced key has |p-q| ~ sqrt(N) with a
large odd part, so this is a special-case catcher run cheaply as an early probe, not
a general factorizer.
"""
from __future__ import annotations

from math import isqrt
from time import perf_counter


def sqrt_mod_2k(n, k):
    """All x in [0, 2^k) with x*x ≡ n (mod 2^k), for odd n. Lifts bit by bit."""
    n &= (1 << k) - 1
    if k == 0:
        return [0]
    if k == 1:
        return [n & 1]
    if k == 2:
        return [1, 3] if n % 4 == 1 else []
    if n % 8 != 1:            # odd squares are 1 mod 8; no root otherwise
        return []
    roots = [1, 3, 5, 7]       # the four square roots of 1 mod 8
    for j in range(3, k):
        mod = 1 << (j + 1)
        target = n & (mod - 1)
        nxt = []
        for r in roots:
            for cand in (r, r + (1 << j)):
                if (cand * cand - target) % mod == 0:
                    nxt.append(cand % mod)
        roots = sorted(set(nxt))
    return roots


def _scan_class(n, root, M, root_sqrt, blocks):
    """Walk a ≡ root (mod M) upward from sqrt(N); test a*a - N for a square."""
    start = (root_sqrt // M) * M + root
    if start < root_sqrt:
        start += M
    a = start
    for _ in range(blocks):
        z = a * a - n
        if z >= 0:
            d = isqrt(z)
            if d * d == z:
                p, q = a - d, a + d
                if 1 < p and p * q == n:
                    return tuple(sorted((p, q)))
        a += M
    return None


def dyadic_midpoint_factor(n, rounds=64, blocks=256, time_budget=None):
    """Try to split an odd semiprime N via 2-adic midpoint classes. Returns (p, q)
    with p < q (verified) or None. `rounds` caps the 2-adic exponent t; `blocks`
    caps the walk length per class."""
    n = int(n)
    if n % 2 == 0:
        return (2, n // 2) if n > 2 else None
    if n < 9:
        return None
    start = perf_counter()
    root_sqrt = isqrt(n)
    if root_sqrt * root_sqrt == n:
        return (root_sqrt, root_sqrt)
    for t in range(0, rounds + 1):
        if time_budget is not None and perf_counter() - start > time_budget:
            return None
        k = 2 * t
        M = 1 << k if k else 1
        if M > (root_sqrt + 1) * max(1, blocks):
            break                      # window already covers past sqrt(N)+interval
        # a-class: a is a sqrt of N mod 2^{2t}.
        for r in (sqrt_mod_2k(n, k) if k else [0]):
            hit = _scan_class(n, r % M, M, root_sqrt, blocks)
            if hit:
                return hit
        # gap-class: a = 2^t * u, so d is a sqrt of -N mod 2^{2t}; derive a from d.
        if k:
            for rd in sqrt_mod_2k((-n) % M, k):
                d0 = rd % M
                # d ≡ d0 (mod M); a = isqrt(N + d^2), test around that d-class.
                dd = d0
                for _ in range(blocks):
                    a = isqrt(n + dd * dd)
                    for aa in (a, a + 1):
                        z = aa * aa - n
                        if z >= 0:
                            e = isqrt(z)
                            if e * e == z and 1 < aa - e and (aa - e) * (aa + e) == n:
                                return tuple(sorted((aa - e, aa + e)))
                    dd += M
    return None


if __name__ == "__main__":
    import argparse
    import json
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("N", type=int)
    ap.add_argument("--rounds", type=int, default=64)
    ap.add_argument("--blocks", type=int, default=256)
    args = ap.parse_args()
    print(json.dumps({"N": args.N, "factors": dyadic_midpoint_factor(args.N, args.rounds, args.blocks)}))
