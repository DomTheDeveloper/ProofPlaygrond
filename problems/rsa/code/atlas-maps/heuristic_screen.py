"""Operationalize the constant-floors paper as a screen for solve(x) heuristics.

The Prime-Pair Function Map reduces every normalized sum of squared rational linear
forms in (p,q) to

    F(p,q) = ( sum_i (a_i p + b_i q)^2 ) / (pq) = f(r) = A r + B + C/r,   r = p/q,

with A = sum a_i^2, B = 2 sum a_i b_i, C = sum b_i^2 (constant-floors paper,
papers/constant-floors/, Theorem 1). This module turns that classification into the
paper's proposed FILTER METHODOLOGY for vetting a candidate solve(x) heuristic before
anyone spends time timing it:

  (1) Reduce the proposal to (A,B,C). If floor(f) is CONSTANT on the balanced band
      1<r<R (Theorem 1 / the 0-through-32 spectrum), DROP it: a constant gives the
      same higher/lower answer on both sides of every sawtooth cut, so it is useless
      as a predictor.
  (2) DROP algebraic duplicates: two proposals with the same (A,B,C) are the same
      function; keep one.
  (3) For survivors ask the two concrete questions the paper poses:
        Q1  Is it computable from N alone (before knowing p,q)?
        Q2  Does it reject any candidate the CURRENT solver still accepts?
      Pass BOTH -> WORTH_TIMING. Fail Q1 -> needs the factors (useless). Fail Q2 ->
      REDUNDANT with a filter the solver already has (e.g. the mod-144 Fermat wheel).

Honest scope (the paper's own): this ACCELERATES the search for a useful filter by
cheaply rejecting constants, duplicates, factor-dependent quantities, and
already-subsumed wheels. It yields no RSA-280 factorization and exposes no backdoor;
the whole point is what can be computed from N before p,q are known.
Refs: papers/constant-floors/paper.tex (Thm 1 band certificate; Thm 2 spectrum;
Sec 5 mod-144/576), verify.py.
"""
from __future__ import annotations

from fractions import Fraction as F
from math import gcd, isqrt


# --------------------------------------------------------------------------- #
# Theorem 1 (band certificate) and the (A,B,C) reduction.
# --------------------------------------------------------------------------- #
def reduce_forms(forms):
    """(A,B,C) for sum_i (a_i p + b_i q)^2 over pq. Exact Fractions."""
    A = B = C = F(0)
    for a, b in forms:
        a, b = F(a), F(b)
        A += a * a
        B += 2 * a * b
        C += b * b
    return A, B, C


def constant_floor(forms, ratio_limit=2):
    """The universal floor of f(r)=Ar+B+C/r on 1<r<ratio_limit, or None if it varies.
    Faithful to constant-floors/verify.py (Theorem 1)."""
    R = F(ratio_limit)
    if R <= 1:
        raise ValueError("ratio_limit must exceed 1")
    A, B, C = reduce_forms(forms)
    mid = (1 + R) / 2
    k = (A * mid + B + C / mid) // 1

    def P(level, r):
        return (A * r + (B - level)) * r + C          # A r^2 + (B-level) r + C

    if min(P(k, 1), P(k, R)) < 0:
        return None
    if A:
        v = (k - B) / (2 * A)
        if 1 < v < R and P(k, v) < 0:
            return None
    if max(P(k + 1, 1), P(k + 1, R)) > 0:
        return None
    if A == C == 0 and B == k + 1:
        return None
    return int(k)


def maximum_constant_floor(ratio_limit):
    """floor(4*sqrt(R)/(sqrt(R)-1)^2), the sharp top floor (Theorem 2), no radical."""
    R = F(ratio_limit)

    def attainable(k):
        return (k * (R + 1)) ** 2 <= R * (2 * k + 4) ** 2

    lo, hi = 0, 1
    while attainable(hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if attainable(mid) else (lo, mid)
    return lo


# --------------------------------------------------------------------------- #
# The Fermat-midpoint candidate filters (Section 5), at the residue level.
# A candidate midpoint m survives iff m^2 - N is a square modulo the wheel.
# --------------------------------------------------------------------------- #
def fermat_survivors(N, mod):
    """Residues m (mod `mod`) that a Fermat search keeping m with m^2-N a QR mod `mod`
    still accepts. For mod=1 this is 'bare Fermat' (all residues)."""
    squares = {x * x % mod for x in range(mod)}
    return frozenset(m for m in range(mod) if (m * m - N) % mod in squares)


def eliminated_beyond(proposal_survivors, baseline_survivors):
    """Candidates the baseline still accepts but the proposal rejects."""
    return baseline_survivors - proposal_survivors


# --------------------------------------------------------------------------- #
# The screen.
# --------------------------------------------------------------------------- #
DROP_CONSTANT = "drop: constant floor (same on both sides of every cut)"
DROP_DUPLICATE = "drop: algebraic duplicate of a kept (A,B,C)"
DROP_NOT_FROM_N = "drop: needs p,q (not computable from N alone)"
REDUNDANT = "redundant: eliminates nothing the current solver still accepts"
WORTH_TIMING = "worth timing: computable from N and prunes live candidates"


def screen(name, *, forms=None, from_N, proposal_survivors=None,
           baseline_survivors=None, seen=None, ratio_limit=2):
    """Vet one proposed heuristic. Returns (verdict, detail).

    forms: the (a,b) list if the proposal is a sum of squared linear forms (so its
      constant floor can be certified); omit for a non-form proposal (e.g. a wheel).
    from_N: True iff the quantity is computable from N before p,q are known (Q1).
    proposal_survivors / baseline_survivors: the residue sets for Q2 (what the proposal
      keeps vs what the current solver keeps); omit when not a candidate filter.
    seen: a dict of kept (A,B,C) -> name, mutated to deduplicate across calls."""
    detail = {"name": name}
    if forms is not None:
        A, B, C = reduce_forms(forms)
        detail["ABC"] = (str(A), str(B), str(C))
        cf = constant_floor(forms, ratio_limit)
        detail["constant_floor"] = cf
        if cf is not None:
            return DROP_CONSTANT, detail
        if seen is not None:
            key = (A, B, C)
            if key in seen:
                detail["duplicate_of"] = seen[key]
                return DROP_DUPLICATE, detail
            seen[key] = name
    if not from_N:
        return DROP_NOT_FROM_N, detail
    if proposal_survivors is not None and baseline_survivors is not None:
        extra = eliminated_beyond(proposal_survivors, baseline_survivors)
        detail["eliminates_beyond_solver"] = len(extra)
        if not extra:
            return REDUNDANT, detail
    return WORTH_TIMING, detail


# --------------------------------------------------------------------------- #
# Demonstration on the paper's own examples + a useful case.
# --------------------------------------------------------------------------- #
COORDS = {"p": (1, 0), "q": (0, 1), "s": (1, 1), "h": (1, -1),
          "M": (F(1, 2), F(1, 2)), "u": (F(1, 2), F(-1, 2))}


def _diff(x, y):
    (a, b), (c, d) = COORDS[x], COORDS[y]
    return (a - c, b - d)


def demo(N=None):
    import json
    if N is None:
        N = 1000003 * 1000033          # a balanced example coprime to 6
    out = []
    seen = {}

    # (i) An atlas constant equation: (q-s)^2 + (M-u)^2 over N -> floor 2 everywhere.
    out.append(("(q-s)^2+(M-u)^2",) + screen(
        "(q-s)^2+(M-u)^2", forms=[_diff("q", "s"), _diff("M", "u")],
        from_N=True, seen=seen))
    # (ii) The top-floor witness (157p+222q)^2/66^2 -> floor 32 everywhere: constant.
    out.append(("(157p+222q)/66 witness",) + screen(
        "(157p+222q)/66", forms=[(F(157, 66), F(222, 66))], from_N=True, seen=seen))
    # (iii) A VARYING form (3p-5q)^2: floor is not constant -> survives to Q1/Q2.
    out.append(("(3p-5q)^2 [needs p,q]",) + screen(
        "(3p-5q)^2", forms=[(3, -5)], from_N=False, seen=seen))
    # (iv) The mod-144 Fermat wheel vs a BARE Fermat loop: prunes 132-136/144 -> useful.
    bare = fermat_survivors(N, 1 * 144)            # bare = accept all 144 residues
    bare_all = frozenset(range(144))
    wheel144 = fermat_survivors(N, 144)
    out.append(("mod-144 wheel vs bare Fermat",) + screen(
        "mod-144 wheel (vs bare)", from_N=True,
        proposal_survivors=wheel144, baseline_survivors=bare_all))
    # (v) The SAME mod-144 wheel vs a solver ALREADY using it: eliminates exactly 0.
    out.append(("mod-144 wheel vs mod-144 solver",) + screen(
        "mod-144 wheel (vs mod-144)", from_N=True,
        proposal_survivors=wheel144, baseline_survivors=wheel144))

    print("N =", N, " (|survivors mod 144| =", len(wheel144), "of 144)")
    for label, verdict, detail in out:
        print("  %-32s -> %s" % (label, verdict))
        if "eliminates_beyond_solver" in detail:
            print("       eliminates beyond solver:", detail["eliminates_beyond_solver"])
    return out


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("-N", type=int, default=None)
    ap.parse_args()
    demo()
