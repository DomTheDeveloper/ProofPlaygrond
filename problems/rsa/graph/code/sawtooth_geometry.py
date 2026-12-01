"""Explore the local geometry of the sawtooth hilo comparator -- cavity, tooth-tip,
the two sides, neighbors -- for a quicker hi/lo decision, and measure what each
strategy actually buys.

The comparator value is V(R) = R*S - R^2 - N = (p-R)(R-q) = -(R-p)(R-q), with
S = p+q. As a function of the cut R it is a downward PARABOLA:

    * ZEROS at R = p and R = q            (the TOOTH TIPS: V=0, sign flips, hardest);
    * PEAK  at R = a* = (p+q)/2 = S/2      (the CAVITY/apex: V = u^2 = ((p-q)/2)^2,
                                            largest margin, easiest decision);
    * two SIDES: V' = S - 2R > 0 for R<a* (ascending) and < 0 for R>a* (descending);
    * reflection R <-> N/R fixes the envelope S0(R)=R+N/R (S0(R)=S0(N/R)).

The decisive fact this geometry exposes: ONE measurement of the VALUE V(R) gives
S = (V + R^2 + N)/R = p+q -> the factors (O(1)!). But V needs S to compute -- it is
NOT N-only. The N-only oracle (frontier_sieve.hilo_from_sum_bracket) returns only
the SIGN of V given a bracket on S. So you get sign, not value: you can binary-
search the sign, not parabola-fit the value. Each decision needs bracket precision
eps < |V(R)|/R; at the tooth tip (R ~ p) that is ~ gap/sqrt(N) = the scale-free gap
= a* <=> factoring. We measure the margin geometry and the strategies below.
"""
import sys
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code" / "atlas-maps"))
from frontier_sieve import hilo_from_sum_bracket


def V(N, R, p, q):
    """The comparator value (analysis: uses p,q). = R*(p+q) - R^2 - N = (p-R)(R-q)."""
    return R * (p + q) - R * R - N


def recover_factors_from_one_value(N, R, v):
    """ONE probe of the margin VALUE gives S=p+q -> the factors. (This is why the
    value is NOT N-only: measuring it is factoring.)"""
    if R == 0:
        return None
    if (v + R * R + N) % R:
        return None
    S = (v + R * R + N) // R                     # = p+q
    disc = S * S - 4 * N
    if disc < 0:
        return None
    d = isqrt(disc)
    if d * d != disc:
        return None
    p, q = (S - d) // 2, (S + d) // 2
    return (p, q) if p * q == N and p > 1 else None


def margin_geometry(N, p, q):
    """Sample V(R) at the cavity, the apex (midpoint), the tips, and neighbors."""
    root = isqrt(N); a = (p + q) // 2; u = (q - p) // 2
    pts = {
        "cavity (R=sqrtN)": (root, V(N, root, p, q)),
        "apex/midpoint (R=a*)": (a, V(N, a, p, q)),
        "tooth tip (R=p)": (p, V(N, p, p, q)),
        "tooth tip (R=q)": (q, V(N, q, p, q)),
        "neighbor of tip (R=p+1)": (p + 1, V(N, p + 1, p, q)),
        "neighbor of tip (R=p-1)": (p - 1, V(N, p - 1, p, q)),
    }
    return {k: {"R": R, "V": v, "margin": abs(v)} for k, (R, v) in pts.items()}, a, u


def one_value_factors(N, p, q):
    """Demonstrate: one margin VALUE at any R recovers the factors in O(1)."""
    root = isqrt(N)
    R = root + 7
    v = V(N, R, p, q)
    rec = recover_factors_from_one_value(N, R, v)
    return rec == tuple(sorted((p, q)))


def precision_needed(N, R, p, q):
    """Bracket half-width eps that resolves the cut at R: eps < |V(R)|/R."""
    return abs(V(N, R, p, q)) / R if R else 0.0


def strategy_scan(N, p, q):
    """Compare where the hilo decision is cheap vs expensive along the search.
    Precision needed at: cavity, quartile cuts, and near the tooth tip."""
    root = isqrt(N); a = (p + q) // 2
    rows = []
    for name, R in (("cavity sqrtN", root), ("apex a*", a),
                    ("near tip R=p+gap/4", p + max(1, (q - p) // 4)),
                    ("near tip R=p+8", p + 8), ("tip R=p+1", p + 1)):
        rows.append({"where": name, "R_minus_sqrtN_bits": max(0, (abs(R - root)).bit_length()),
                     "precision_eps_needed_bits": max(0, int(precision_needed(N, R, p, q)).bit_length())})
    return rows


def reflection(N, p, q):
    """The reflection R <-> N/R and whether paired probes help. S0(R)=R+N/R is
    symmetric; the two tips p,q are the two intersections of S=p+q with S0."""
    root = isqrt(N)
    R = root + (root // 7 + 1)
    Rref = N // R
    return {"R": R, "N_over_R": Rref, "S0(R)=R+N/R": R + N // R, "S0(N/R)": Rref + N // Rref,
            "envelope_symmetric": abs((R + N // R) - (Rref + N // Rref)) <= 2,
            "note": "reflection maps a cut above sqrtN to its partner below; it fixes the envelope but "
                    "still only gives SIGN per side -- no extra certain bit for free"}


def main():
    import json
    import random
    rng = random.Random(9)
    def npr(x):
        x |= 1
        small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
        def pr(n):
            for d in small:
                if n % d == 0:
                    return n == d
            dd, s = n - 1, 0
            while dd % 2 == 0:
                dd //= 2; s += 1
            for aa in small:
                xx = pow(aa, dd, n)
                if xx in (1, n - 1):
                    continue
                for _ in range(s - 1):
                    xx = xx * xx % n
                    if xx == n - 1:
                        break
                else:
                    return False
            return True
        while not pr(x):
            x += 2
        return x
    p = npr(rng.randrange(1 << 31, 1 << 32)); q = npr(rng.randrange(1 << 31, 1 << 32))
    N = p * q
    geom, a, u = margin_geometry(N, p, q)
    # sanity: the N-only sign oracle agrees with sign(V) when the bracket is tight
    s_true = p + q
    agree = 0; tot = 0
    for R in (a, isqrt(N) + 5, p + 10, q - 10):
        if R <= isqrt(N):
            continue
        tot += 1
        dec = hilo_from_sum_bracket(N, R, s_true, s_true)   # exact bracket -> exact sign
        want = "HIGHER" if p > R else ("LOWER" if p < R else "FOUND")
        if dec == want or dec == "FOUND":
            agree += 1
    out = {
        "comparator": "V(R) = R*S - R^2 - N = (p-R)(R-q); parabola: zeros at p,q (tips), apex at a*=(p+q)/2",
        "margin_geometry": geom,
        "apex_is_midpoint_a*": a, "apex_margin_equals_u^2": geom["apex/midpoint (R=a*)"]["margin"] == u * u,
        "one_margin_VALUE_recovers_factors_O(1)": one_value_factors(N, p, q),
        "precision_needed_along_search_bits": strategy_scan(N, p, q),
        "reflection": reflection(N, p, q),
        "sign_oracle_agrees_with_true_sign": f"{agree}/{tot}",
        "verdict": (
            "The sawtooth geometry is beautiful and DECISIVE -- and that is exactly why it is unprobeable. "
            "V(R)=(p-R)(R-q) is a downward parabola: apex at the MIDPOINT a*=(p+q)/2 (margin = u^2, the easiest "
            "decision), zeros at the TOOTH TIPS p,q (margin 0, the hardest), ascending on the left side, descending "
            "on the right. CAVITY (R~sqrtN) has a healthy margin; NEIGHBORS of a tip have tiny margin ~gap. The "
            "decisive catch: ONE measurement of the VALUE V(R) yields S=(V+R^2+N)/R=p+q -> the factors in O(1) "
            "(verified) -- but computing V needs S, so the value is NOT N-only; it IS factoring. The N-only oracle "
            "returns only the SIGN of V given a bracket on S. So every local strategy -- cavity-first, reflection "
            "R<->N/R, margin-scheduling (do big-margin cuts first), neighbor probing -- helps SCHEDULE and ORDER the "
            "cheap sign decisions, but the final tooth-tip decision needs bracket precision eps < |V|/R ~ gap/sqrt(N) "
            "= the scale-free gap = a* <=> factoring. Quicker hilo: yes for the easy (large-margin) cuts; the "
            "tooth-tip stays gap-hard. The geometry turns a* <=> factoring into a picture: the apex you must find "
            "IS the midpoint."),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
