"""Sawtooth-A: a certified-exclusion frontier comparator over the factor-sum axis.

Built directly on the published weighted-sum locator (`sawtooth_locator`). The
locator makes the *cost of candidate location* exact; this module turns that into
a planning primitive: given a pool of "public rows" -- each a residue-class budget
window (a, b, m, r, K) -- rank them by how much of the search space they
*certifiably exclude per unit cost*, and greedily advance a cut across the axis.

Setting (a = b = 1). For N = p q the only productive sum is S* = p + q, and

        S*^2 - 4N = (p - q)^2   is a perfect square,

so a candidate sum S is settled by one test: disc = S^2 - 4N a perfect square
=> FIND (recover p, q); otherwise S is EXCLUDED -- certified not to be the factor
sum. A branch row r (mod m) lifts to S == tau (mod D), D = m * gcd(b r^2 - a N, m),
so its K targets are an arithmetic progression of candidate sums; every target it
tests is either the find or a certified exclusion.

The frontier comparator:
  * efficiency(row)  = (new candidate sums it covers) / (its cost K),
  * greedily lay the most efficient row, advance the cut (smallest uncovered S),
  * stop on a FIND, or when the axis is fully settled.

HONEST SCOPE -- the wall is explicit here, not hidden. The branch rows only
*partition* the axis by residue class; their union must still cover every integer
sum in the candidate interval, so the total cost to settle is exactly the axis
width. For a balanced semiprime (|p - q| ~ sqrt N, as RSA uses) that width is
Theta(sqrt N) -- exponential in the bit length. The comparator chooses *which
published rows to buy first* and surfaces a find the instant a laid row hits S*;
it does not shrink the exponential total. Nothing here factors a balanced RSA
modulus. `cost_to_settle` and `_verify` demonstrate the exponential curve.
"""
from math import gcd, isqrt, log2

from sawtooth_locator import budget_window, partial_lift, _isqrt_ceil


# --- the candidate factor-sum axis -------------------------------------------
def sum_axis(N, max_gap=None):
    """Return (lo, hi): the a-priori range of the factor sum S = p + q.

    lo = ceil(2 sqrt N) (reached when p = q). With ``max_gap`` an assumed bound
    on |p - q|, hi = floor(sqrt(4N + max_gap^2)) (the balanced window, what RSA
    actually sits in); otherwise hi = N // 3 + 2 (smallest odd proper factor 3).
    """
    lo = _isqrt_ceil(4 * N)                       # ceil(sqrt(4N)) = ceil(2 sqrt N)
    if max_gap is None:
        hi = N // 3 + 2
    else:
        hi = isqrt(4 * N + max_gap * max_gap)
    return lo, hi


def classify(N, S):
    """Settle one candidate sum S. Return ('FIND', p) or ('EXCLUDE', None)."""
    disc = S * S - 4 * N
    if disc >= 0:
        d = isqrt(disc)
        if d * d == disc and (S + d) % 2 == 0:
            p = (S + d) // 2
            if 1 < p < N and N % p == 0:
                return "FIND", p
    return "EXCLUDE", None


# --- a public row: the candidate sums one budget window certifies -------------
def row_targets(N, a, b, m, r, lo, hi):
    """The candidate sums in [lo, hi] that row (a, b, m, r) tests: the budget
    window's progression S == tau (mod D), S >= lo, truncated at hi. Returns
    (targets, D). Cost of the row is len(targets)."""
    if gcd(N, m) != 1 or gcd(r, m) != 1:
        return [], 0
    g, D, tau = partial_lift(N, a, b, r, m)
    if D <= 0:
        return [], 0
    # first target >= max(lo, c) congruent to tau (mod D); step by D up to hi
    c = _isqrt_ceil(4 * a * b * N)
    start = max(lo, c)
    u0 = tau + D * (-(-(start - tau) // D))       # tau + D*ceil((start-tau)/D)
    if u0 < start:
        u0 += D
    K = 0 if u0 > hi else (hi - u0) // D + 1
    if K <= 0:
        return [], D
    # use the published primitive to generate the K targets (keeps us honest)
    win = budget_window(N, a, b, m, r, K)
    targets = [t for t in win["targets"] if lo <= t <= hi]
    return targets, D


def make_rows(N, moduli, lo, hi, a=1, b=1):
    """A pool of public rows: every coprime residue class r (mod m) for each m,
    each as (a, b, m, r, targets, D, cost). Cost = number of candidate sums it
    tests. Rows with the same m are disjoint; different m overlap."""
    rows = []
    for m in moduli:
        if gcd(N, m) != 1:
            continue
        for r in range(m):
            if gcd(r, m) != 1:
                continue
            targets, D = row_targets(N, a, b, m, r, lo, hi)
            if targets:
                rows.append({"a": a, "b": b, "m": m, "r": r,
                             "targets": frozenset(targets), "D": D,
                             "cost": len(targets)})
    return rows


# --- the frontier comparator --------------------------------------------------
def frontier_cover(N, rows, max_gap=None, stop_on_find=True, max_cost=None):
    """Greedily lay the most efficient uncovered-sum-per-cost row, advancing the
    cut across the axis. Returns a ledger dict.

    efficiency = |new candidate sums| / cost. On a FIND the factor is returned at
    once (with stop_on_find). Settled == every integer sum on the axis covered by
    some laid row; the cumulative cost at that point equals the axis width.
    """
    lo, hi = sum_axis(N, max_gap)
    axis = set(range(lo, hi + 1))
    covered = set()
    laid, cum_cost = [], 0
    factor = None
    pool = [dict(row) for row in rows]
    while pool:
        # rank by exclusion-per-cost against the current cut
        best, best_eff, best_new = None, -1.0, None
        for row in pool:
            new = row["targets"] - covered
            new &= axis
            if not new:
                continue
            eff = len(new) / row["cost"]
            if eff > best_eff:
                best, best_eff, best_new = row, eff, new
        if best is None:
            break
        if max_cost is not None and cum_cost + best["cost"] > max_cost:
            break
        cum_cost += best["cost"]
        covered |= best_new
        pool.remove(best)
        # settle the newly covered sums; a find ends it
        found_here = None
        for S in sorted(best_new):
            kind, p = classify(N, S)
            if kind == "FIND":
                found_here = p
                break
        frontier = min(axis - covered) if axis - covered else None
        laid.append({"m": best["m"], "r": best["r"], "cost": best["cost"],
                     "new": len(best_new), "eff": round(best_eff, 4),
                     "cum_cost": cum_cost, "frontier": frontier})
        if found_here is not None:
            factor = found_here
            if stop_on_find:
                break
    settled = not (axis - covered)
    return {"factor": factor, "settled": settled, "cum_cost": cum_cost,
            "axis_width": hi - lo + 1, "n_rows_laid": len(laid),
            "frontier": (min(axis - covered) if axis - covered else None),
            "ledger": laid}


# --- the honest exponential: cost to settle == axis width --------------------
def cost_to_settle(N, max_gap=None):
    """The total number of candidate sums that must be settled = axis width. No
    arrangement of branch rows beats it (the rows only partition the axis)."""
    lo, hi = sum_axis(N, max_gap)
    return hi - lo + 1


def _verify():
    from random import Random
    rng = Random(20260601)
    out = {}

    def rp(bits):
        while True:
            n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if n > 2 and all(n % d for d in range(3, isqrt(n) + 1, 2)):
                return n

    # All functional tests run in the balanced window (max_gap >= true |p-q|),
    # which is the RSA regime and keeps the axis small; `rp` draws same-bit
    # primes so |p-q| < sqrt N <= max_gap always.
    # ---- soundness: a row NEVER certifies the true sum S* as EXCLUDE ----------
    sound = 0
    for _ in range(250):
        p, q = rp(10), rp(10)
        while q == p:
            q = rp(10)
        N = p * q
        Sstar, gap = p + q, abs(p - q)
        lo, hi = sum_axis(N, max_gap=gap)
        assert lo <= Sstar <= hi, (N, lo, Sstar, hi)      # true sum is on the axis
        rows = make_rows(N, (3, 5, 7, 8, 9, 11), lo, hi)
        for row in rows:
            for S in row["targets"]:
                kind, pf = classify(N, S)
                if S == Sstar:
                    assert kind == "FIND" and pf in (p, q), (N, S, kind, pf)
                elif kind == "FIND":
                    # never a false witness: any FIND is a genuine divisor
                    assert 1 < pf < N and N % pf == 0, (N, S, pf)
        sound += 1
    out["soundness_true_sum_never_excluded"] = sound

    # ---- completeness: the frontier finds the factor -------------------------
    comp = 0
    for _ in range(150):
        p, q = rp(11), rp(11)
        while q == p:
            q = rp(11)
        N = p * q
        lo, hi = sum_axis(N, max_gap=abs(p - q))
        rows = make_rows(N, (3, 5, 7), lo, hi)
        res = frontier_cover(N, rows, max_gap=abs(p - q))
        assert res["factor"] in (p, q), (N, p, q, res["factor"])
        comp += 1
    out["completeness_frontier_finds_factor"] = comp

    # ---- comparator: greedy efficiency non-increasing; no free lunch ---------
    mono = nofl = 0
    for _ in range(150):
        p, q = rp(11), rp(11)
        while q == p:
            q = rp(11)
        N = p * q
        gap = abs(p - q)
        lo, hi = sum_axis(N, max_gap=gap)
        rows = make_rows(N, (3, 5, 7), lo, hi)
        res = frontier_cover(N, rows, max_gap=gap, stop_on_find=False)
        effs = [row["eff"] for row in res["ledger"]]
        assert effs == sorted(effs, reverse=True), (N, effs)   # greedy monotone
        mono += 1
        # No free lunch: every certified exclusion costs one test, so the total
        # cost to cover is at least the number of distinct sums covered, and the
        # covered set never exceeds the axis width.
        covered = set()
        for row in rows:
            covered |= set(row["targets"])
        assert res["cum_cost"] >= len(covered), (N, res["cum_cost"], len(covered))
        assert len(covered) <= res["axis_width"], (N, len(covered), res["axis_width"])
        nofl += 1
    out["comparator_efficiency_monotone"] = mono
    out["comparator_no_free_lunch"] = nofl

    # ---- the wall: axis width is exponential in the bit length ----------------
    # balanced window (|p-q| ~ sqrt N): width ~ c * sqrt N -> log2 ~ bits/2
    curve = []
    for bits in (40, 60, 80, 120, 160, 200):
        N = (1 << (bits - 1)) + 12345        # representative magnitude
        gap = isqrt(N)                        # balanced RSA gap ~ sqrt N
        w = cost_to_settle(N, max_gap=gap)
        curve.append((bits, w, round(log2(max(1, w)), 1)))
    # log2(width) grows ~ linearly with bits at slope ~1/2 -> exponential cost
    slope = (curve[-1][2] - curve[0][2]) / (curve[-1][0] - curve[0][0])
    assert 0.45 <= slope <= 0.60, (slope, curve)
    out["wall_balanced_window_log2_slope"] = round(slope, 3)
    out["wall_curve_bits_width_log2"] = curve
    return out


if __name__ == "__main__":
    import json
    print(json.dumps(_verify(), indent=2))
    print("sawtooth-A frontier comparator verified: sound (true sum never "
          "excluded), complete (full cover finds the factor), greedy efficiency "
          "monotone, and the cost to settle is the axis width -- exponential.")
