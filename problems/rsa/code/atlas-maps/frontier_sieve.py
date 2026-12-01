"""The budget-window RECURRENCE and three frontier planning primitives.

Builds on `sawtooth_locator.py` (the independent Python reproduction of the
candidate-location results: `partial_lift`, `budget_window`, `minimax_weight`).
Those are *static* local tools -- one lift, one window, one width-minimizing
slope. This module adds the piece they do not have: how a row's certified budget
window MOVES as the budget K grows, and three planners that use that motion to
attack a sawtooth Hilo cut.

------------------------------------------------------------------------------
THE RECURRENCE (exact).  For a public row F_{a,b}(x)=aN/x+bx on the branch
x = r (mod m), the budget-K region is the strict root interval of
b x^2 - T_K x + aN  with  T_K = u0 + K D   (candidate-location paper, sec.9-10).
Let x-(K) <= x+(K) be its two real roots.  By Vieta,

        x-(K) * x+(K) = aN / b                (INVARIANT in K)
        x-(K) + x+(K) = T_K / b = (u0 + K D)/b.

So every budget window of a given row is a chord of the ONE fixed hyperbola
x- x+ = aN/b, and one unit of budget moves the endpoint sum by exactly D/b.  The
outer frontier therefore advances at the exact rate

        d x+ / dK = (D/b) * x+ / (x+ - x-),

which is large near balance (x+ ~ x-, the window opens fast) and decreases to
D/b once the window is unbalanced.  Pushing an exclusion frontier from the
balance point sqrt(aN/b) out to an endpoint f costs

        K(f) = ( b f + aN/f - u0 ) / D         targets on this branch.

------------------------------------------------------------------------------
HONEST SCOPE.  Each window is an exact certificate: a K=0 window excludes its
whole residue branch with no decode at all, and a positive-K window is decoded
by exactly K quadratics.  But a complete Hilo side exclusion needs the frontier
to reach across the side, and K(f) above is Theta(width / D) targets PER residue
branch, with D <= m^2 and m polynomial in log N -- so a full side costs
Theta(side_width / g) ~ exponential in log N.  Maximizing D (full stationarity,
g=m, D=m^2) is the only lever and only improves the constant/exponent, never the
exponential.  This is sharper planning and the exact cost of a cut, NOT a
sub-exponential factorizer, and it factors no balanced RSA modulus.  The proven
N^{1/5} actual-row barrier (papers/sieve-barriers) and the candidate-location
"wall" both stand.  Directions and derivations: FRONTIER-SIEVES.md.
"""
from __future__ import annotations

from fractions import Fraction
from math import floor, gcd, isqrt, sqrt

import sawtooth_locator as sl


# --------------------------------------------------------------------------- #
# The recurrence: how a row's window moves with the budget K.
# --------------------------------------------------------------------------- #
def window_invariant(N, a, b):
    """The fixed product x-(K) * x+(K) = aN/b shared by every budget window of a
    row with weights (a, b). Exact Fraction."""
    return Fraction(a * N, b)


def frontier_advance(N, a, b, m, r, K):
    """One step of the recurrence for row (a,b,m,r) at budget K.

    Returns a dict with the exact integer window endpoints (L_K, U_K) [from
    sawtooth_locator], the invariant product, the real outer root x+(K), the
    exact marginal advance U_{K+1} - U_K, and the closed-form rate dx+/dK."""
    win = sl.budget_window(N, a, b, m, r, K)
    win_next = sl.budget_window(N, a, b, m, r, K + 1)
    D, T = win["D"], win["T"]
    disc = T * T - 4 * a * b * N
    out = {"L": None, "U": None, "D": D, "T": T,
           "invariant_product": window_invariant(N, a, b),
           "x_plus": None, "x_minus": None, "marginal_U": None, "rate_dU_dK": None}
    if win["region"]:
        out["L"], out["U"] = win["region"]
    if disc > 0:
        root = sqrt(disc)
        xp = (T + root) / (2 * b)
        xm = (T - root) / (2 * b)
        out["x_plus"], out["x_minus"] = xp, xm
        if xp != xm:
            out["rate_dU_dK"] = (D / b) * xp / (xp - xm)
    if win["region"] and win_next["region"]:
        out["marginal_U"] = win_next["region"][1] - win["region"][1]
    return out


def cover_cost(N, a, b, m, r, frontier, *, upper=True):
    """Smallest budget K so this row's window reaches `frontier` on one side.

    For `upper=True`, the least K with outer root x+(K) >= frontier (the window's
    upper endpoint U_K covers up to `frontier`); for `upper=False`, the least K
    with inner root x-(K) <= frontier.  Closed form from the recurrence:
    x+ >= f  <=>  T >= b f + aN/f.  Returns K (a nonnegative int; it can be
    astronomically large -- that is the honest cost, not an error)."""
    g, D, tau = sl.partial_lift(N, a, b, r, m)
    c = sl._isqrt_ceil(4 * a * b * N)
    u0 = tau + D * sl._ceil_div(c - tau, D)
    # Need `frontier` STRICTLY inside the open region b x^2 - T x + aN < 0, so that
    # the strict integer endpoint U_K >= frontier: require T*frontier > b f^2 + aN,
    # i.e. T >= floor((b f^2 + aN)/f) + 1.
    T_min = (b * frontier * frontier + a * N) // frontier + 1
    if T_min <= u0:
        return 0
    return sl._ceil_div(T_min - u0, D)


def side_cover_cost(N, lo, hi, m, a=1, b=1):
    """Total budget targets to certify NO divisor of N lies in [lo, hi], by
    covering every unit residue branch mod m with one budget window reaching hi.

    Returns a dict: per-branch costs and the exact total.  This is the direction-A
    bound on the work to settle a cut whose decisive side is [lo, hi].  The total
    is Theta((hi reach)/D) * phi(m) -- exponential for a full side, cheap for a
    thin cut near sqrt(N).  Branches where gcd(N,m)>1 expose a factor directly."""
    if gcd(N, m) != 1:
        return {"factor_via_gcd": gcd(N, m), "total_targets": 0, "branches": {}}
    per = {}
    total = 0
    for r in range(1, m):
        if gcd(r, m) != 1:
            continue
        k = cover_cost(N, a, b, m, r, hi, upper=True)
        per[r] = k
        total += k
    return {"total_targets": total, "branches": per, "modulus": m,
            "interval": (lo, hi), "note": "exact per-branch decode budget; "
            "exponential in log N for a full side (Theta(width/D))"}


# --------------------------------------------------------------------------- #
# Direction B: a selection rule over a restricted family (not the full W x W box)
# --------------------------------------------------------------------------- #
def stationarity_slope(N, a, m, r, A, Z, *, box=None):
    """Pick a slope b from the FULL-STATIONARITY class b = aN r^{-2} (mod m)
    (which forces g=m, D=m^2) that is nearest the width-minimizer b*=aN/(AZ).

    By the endpoint-balanced-weight theorem the width rho(b) is unimodal with
    minimum at b*, so among the arithmetic progression of admissible slopes the
    width-minimizer is one of the two bracketing b*.  This replaces the
    phi(m)*W^2 box scan of the planner with O(1) candidates per (a,m,r).

    Returns (b, width_rank) with b the chosen positive slope, or None if the
    class has no admissible positive member (e.g. r not a unit).  `box` caps b."""
    if gcd(r, m) != 1 or gcd(N, m) != 1:
        return None
    rinv = pow(r % m, -1, m)
    base = (a * N % m) * (rinv * rinv % m) % m          # b = aN r^{-2} (mod m)
    bstar = Fraction(a * N, A * Z)                       # minimax_weight
    # class members bracketing b*: base + m*k for k around floor((b*-base)/m)
    kf = floor((bstar - base) / m)
    cands = []
    for kk in (kf - 1, kf, kf + 1, kf + 2):
        b = base + m * kk
        if b >= 1 and (box is None or b <= box):
            cands.append(b)
    if not cands:
        # smallest positive member of the class
        b = base if base >= 1 else base + m
        if box is None or b <= box:
            cands = [b]
    if not cands:
        return None

    def width(b):
        lo, hi = sl.progression_range(N, a, b, A, Z, m, r)
        return hi - lo
    b = min(cands, key=width)
    return b, width(b)


# --------------------------------------------------------------------------- #
# Direction C: decide a Hilo cut from a BRACKET on the factor sum S = p + q.
# --------------------------------------------------------------------------- #
def hilo_from_sum_bracket(N, R, s_lo, s_hi):
    """Decide the sign of p - R from a bracket S = p+q in [s_lo, s_hi], using the
    exact identity  R S - (R^2 + N) = (p - R)(R - q)  (FORMULAS sec.7).  For
    R > sqrt(N) we have R - q > 0, so sign(R S - R^2 - N) = sign(p - R).

    Returns 'HIGHER' (p>R), 'LOWER' (p<R), 'FOUND' (R | N), or 'UNKNOWN' (the
    bracket straddles the pivot S0 = R + N/R and cannot decide).  N-only; the
    bracket is the supplied measurement."""
    if R <= 1 or R >= N:
        return "UNKNOWN"
    if N % R == 0:
        return "FOUND"
    lo = R * s_lo - (R * R + N)
    hi = R * s_hi - (R * R + N)
    if lo > 0 and hi > 0:
        return "HIGHER"
    if lo < 0 and hi < 0:
        return "LOWER"
    return "UNKNOWN"


def cut_resolved(N, R, s_true, eps):
    """Given the true sum s_true and a symmetric measurement half-width eps, is the
    cut at R resolved?  Exactly when the bracket [s_true-eps, s_true+eps] does not
    straddle the pivot, i.e.  |R*s_true - R^2 - N| > R*eps  <=>  |(p-R)(R-q)| > R*eps.
    Used by the checks and by precision planning; needs s_true, so it is analysis,
    not an N-only oracle."""
    return abs(R * s_true - (R * R + N)) > R * eps


def resolvable_pivot_margin(N, R, eps):
    """The N-only guard the measurement must clear to decide cut R at precision eps:
    returns the threshold R*eps.  A bracket of half-width eps decides R iff the
    (unknown) |R S - R^2 - N| exceeds this.  Lets a caller schedule cheap coarse
    cuts (far from a factor, large margin) before the expensive late cuts."""
    return R * eps


if __name__ == "__main__":
    import argparse
    import json
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("N", type=int)
    ap.add_argument("--R", type=int, default=None, help="a sawtooth cut to probe")
    ap.add_argument("-m", type=int, default=12)
    ap.add_argument("-a", type=int, default=1)
    ap.add_argument("-b", type=int, default=1)
    ap.add_argument("-K", type=int, default=0)
    args = ap.parse_args()
    report = {"N": args.N,
              "window_invariant_aN_over_b": str(window_invariant(args.N, args.a, args.b)),
              "frontier_advance": {k: (str(v) if isinstance(v, Fraction) else v)
                                   for k, v in frontier_advance(args.N, args.a, args.b,
                                                                args.m, 1, args.K).items()}}
    if args.R:
        root = isqrt(args.N)
        report["side_cover_cost_lower"] = side_cover_cost(args.N, root + 1, args.R - 1, args.m)
    print(json.dumps(report, indent=1, default=str))
