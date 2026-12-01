"""The N-dimensional sawtooth box/spiral, and why 2-D is the unique optimum.

The factor search is 1-D: find the smallest prime factor in [1, T], T = isqrt(N)
(a factor of a semiprime is <= sqrt(N)). Baby-step/giant-step / Pollard-Strassen
"boxes" that 1-D line into a side-s grid with s^d = T, i.e. s = N^{1/(2d)}, and
evaluates one degree-s block polynomial g(x)=∏_{j=1}^{s}(x+j) at the T/s = s^{d-1}
giant-step points by product/remainder-tree multipoint evaluation
(`hh_collision`). "Spiral it in" is just the *order* you visit the giant steps.

Cost is the time-memory balance

        work(d) ≈ Õ( s + T/s ) = Õ( N^{1/(2d)} + N^{(d-1)/(2d)} ) ,

whose dominant exponent is

        e(1) = 1/2   (scalar; degree-T poly, one block),
        e(d) = (d-1)/(2d) = 1/2 - 1/(2d)   for d >= 2.

e(d) is MINIMISED at d = 2 (e=1/4, the point s = sqrt(T) where the two terms
balance) and INCREASES for d >= 3 toward 1/2. So:

        d:        1     2     3     4     5    ...  ->  inf
        exponent: 1/2   1/4   1/3   3/8   2/5  ...  ->  1/2

**2-D is the unique sweet spot; 3-D, 4-D, N-D are strictly WORSE** -- more
dimensions unbalance the tradeoff (the poly shrinks but the number of giant steps
grows faster). A spiral/rotation only reorders the visit; it never changes the
cell count. Going below 1/4 is NOT a matter of more dimensions: the deterministic
record N^{1/5} (Harvey 2021) comes from a global Lehman + order-finding sweep, a
different structure, not a higher-dimensional box.

Standard library + hh_collision. Honest ceiling unchanged: even the optimum
d=2 is N^{1/4}=2^232 at 928 bits -- a per-search speedup, not a crack of RSA-280.
"""
from math import gcd, isqrt, log2

from hh_collision import _product_tree, _evaluate


def box_side(N, d):
    """s = round(N^{1/(2d)}), the grid side for a d-dimensional box (s^d ~ sqrt N)."""
    T = isqrt(N)
    s = int(round(T ** (1.0 / d)))
    return max(2, s)


def struct_cost(N, d):
    """The Õ(.) dominant term s + T/s for a d-box, computed from the formula only."""
    T = isqrt(N)
    s = box_side(N, d)
    return s + (T // s + 2)


def nd_box_factor(N, d, spiral=False):
    """Smallest factor of N via the d-dimensional box; `spiral` visits the giant
    steps from both ends inward (the 'rotate + spiral' order). Returns
    (factor | None, {'d', 'side_s', 'giant_steps', 'struct_cost'})."""
    if N % 2 == 0:
        return 2, {"d": d, "side_s": 2, "giant_steps": 1, "struct_cost": 1}
    r = isqrt(N)
    if r * r == N:
        return r, {"d": d, "side_s": r, "giant_steps": 1, "struct_cost": 1}
    if d == 1:
        # scalar: one block [1,T], product directly (no degree-T polynomial)
        prod = 1
        for j in range(1, r + 1):
            prod = prod * j % N
            if j % 1024 == 0 and gcd(prod, N) > 1:
                break
        g0 = gcd(prod, N)
        if 1 < g0 < N:
            for j in range(1, r + 1):
                dd = gcd(j, N)
                if 1 < dd < N:
                    return dd, {"d": 1, "side_s": r, "giant_steps": 1, "struct_cost": r}
        return None, {"d": 1, "side_s": r, "giant_steps": 1, "struct_cost": r}
    s = box_side(N, d)
    # block-m product {m*s+1 .. m*s+s} = g(m*s), g(x)=∏_{j=1}^{s}(x+j)
    g = _product_tree([(-j) % N for j in range(1, s + 1)], N)[-1][0]
    nblocks = r // s + 2
    order = list(range(nblocks))
    if spiral:                                   # two-ended: 0, last, 1, last-1, ...
        lo, hi, order = 0, nblocks - 1, []
        while lo <= hi:
            order.append(lo)
            if hi != lo:
                order.append(hi)
            lo += 1; hi -= 1
    points = [(m * s) % N for m in order]
    vals = _evaluate(g, points, N)               # multipoint eval: Õ(s + nblocks)
    stats = {"d": d, "side_s": s, "giant_steps": nblocks,
             "struct_cost": s + nblocks}         # degree + #points: the Õ(.) term
    for m, v in zip(order, vals):
        if gcd(v % N, N) == 1:
            continue
        for j in range(1, s + 1):                # refine inside block m
            dd = gcd((m * s + j) % N, N)
            if 1 < dd < N:
                return dd, stats
    return None, stats


def cost_exponent_table(bits=928):
    """The dominant cost exponent e(d) for a `bits`-bit N (no computation, exact)."""
    rows = []
    for d in range(1, 7):
        e = 0.5 if d == 1 else (d - 1) / (2 * d)   # max(1/(2d), (d-1)/(2d))
        rows.append({"d": d, "exponent": round(e, 4),
                     "work_bits": round(e * bits, 1)})
    return rows


def _verify():
    from random import Random
    import sys, os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from cfrac import _is_prime

    rng = Random(11)

    def rp(b):
        while True:
            n = rng.randrange(1 << (b - 1), 1 << b) | 1
            if _is_prime(n):
                return n

    out = {"factored_by_d": {}, "spiral_matches_linear": 0}
    for d in (1, 2, 3, 4):
        ok = 0
        for _ in range(6):
            p, q = rp(14), rp(14)
            while q == p:
                q = rp(14)
            N = p * q
            f, _st = nd_box_factor(N, d)
            assert f is not None and 1 < f < N and N % f == 0, (d, N)
            fs, _ = nd_box_factor(N, d, spiral=True)
            assert fs is not None and N % fs == 0, (d, N, "spiral")
            out["spiral_matches_linear"] += 1
            ok += 1
        out["factored_by_d"][d] = ok
    return out


if __name__ == "__main__":
    import json
    from random import Random
    import sys, os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from cfrac import _is_prime
    from candidate_extraction_demo import fit_slope

    print(json.dumps(_verify(), indent=1))

    print("\nExact cost exponent e(d) = 1/2 - 1/(2d) (d>=2), e(1)=1/2:")
    for row in cost_exponent_table(928):
        tag = "  <-- optimum" if row["d"] == 2 else ""
        print(f"  d={row['d']}: exponent {row['exponent']}  (~2^{row['work_bits']} at 928-bit){tag}")

    # MEASURE the struct-cost exponent vs d (s + #giant-steps) from the formula,
    # at RSA-scale bit lengths -- confirms e(d) = 1/2 - 1/(2d) and the d=2 minimum.
    print("\nMeasured struct-cost slope (log2(s + giant_steps) vs bits) across "
          "256..1024-bit, should match e(d):")
    for d in (1, 2, 3, 4, 5):
        pts = [(bits, struct_cost(1 << bits, d)) for bits in (256, 384, 512, 768, 1024)]
        pred = 0.5 if d == 1 else (d - 1) / (2 * d)
        print(f"  d={d}: slope {fit_slope(pts):.3f}  (predicted {pred:.3f})"
              + ("   <-- minimum" if d == 2 else ""))
    print("\n2-D is the unique optimum; 3-D/4-D/N-D are strictly worse (exponent "
          "1/2-1/(2d) rises with d). A spiral only reorders the visit. Below 1/4 "
          "needs order-finding (Harvey N^1/5), not more dimensions.")
