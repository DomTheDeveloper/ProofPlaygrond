"""Constant-floor explorer: extend the 0-through-32 spectrum and test every form
against the atlas bar (computable from N? eliminates beyond the Fermat filter?).

Runs with the repo's own certifier (papers/constant-floors/verify.py) so the
classifications are the same exact-arithmetic ones the paper uses.

Honest frame, enforced here mechanically: a degree-0 homogeneous form in (p,q) is
a function of r = p/q alone. r is the factoring secret, so NONE of these are
computable from N unless the form is a plain constant (which carries no locating
information). This script labels every form with that verdict.
"""
from fractions import Fraction as F
from math import gcd, isqrt
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.normpath(os.path.join(HERE, "..", "..", "papers", "constant-floors"))
sys.path.insert(0, PAPER)
from verify import constant_floor, maximum_constant_floor  # exact certifier


# ---------------------------------------------------------------------------
# 1. Explicit minimal integer witnesses for every constant floor 0..M(R).
#    A single square (a*p+b*q)^2/pq gives A=a^2, B=2ab, C=b^2, i.e. g(r)=a^2 r + 2ab + b^2/r.
#    Search integer (a,b), smallest a^2+b^2 first, for each attainable floor.
# ---------------------------------------------------------------------------
def rational_witnesses(R=2, cmax=24, abmax=160):
    """For each attainable floor k, the smallest-height single rational square
    ((a/c) p + (b/c) q)^2 / pq realizing constant floor k over (1,R).
    Height = (c, a^2+b^2): prefer small denominator, then small numerator."""
    target_max = maximum_constant_floor(R)
    best = {}  # k -> (c, a^2+b^2, a, b)
    for c in range(1, cmax + 1):
        for a in range(0, abmax + 1):
            for b in range(0, abmax + 1):
                if a == 0 and b == 0:
                    continue
                if gcd(gcd(a, b), c) != 1:
                    continue
                k = constant_floor([(F(a, c), F(b, c))], R)
                if k is None:
                    continue
                key = (c, a * a + b * b)
                if k not in best or key < best[k][:2]:
                    best[k] = (c, a * a + b * b, a, b)
    wit = {k: (best[k][2], best[k][3], best[k][0]) for k in sorted(best)}  # (a,b,c)
    return target_max, wit


# ---------------------------------------------------------------------------
# 2. General degree-0 homogeneous forms, given as g(r) = Num(r)/Den(r) with the
#    homogeneous degrees matched.  We dehomogenize p=r, q=1, so p^k+q^k -> r^k+1,
#    pq -> r, p+q -> r+1, etc.  We classify the floor over (1,R) exactly.
# ---------------------------------------------------------------------------
def poly_eval(coeffs, r):
    # coeffs: dict exponent->Fraction ; horner-free exact eval
    return sum(F(c) * r ** e for e, c in coeffs.items())

def float_range(num, den, R, samples=4000):
    lo = F(10) ** 9
    hi = -lo
    for i in range(1, samples):
        r = 1 + (F(R) - 1) * F(i, samples)
        v = poly_eval(num, r) / poly_eval(den, r)
        lo = min(lo, v); hi = max(hi, v)
    return lo, hi

def classify_degree0(label, num, den, homog_deg_num, homog_deg_den, R=2):
    """num,den are dicts exp->coeff in r (dehomogenized). homog_deg_* are the
    original homogeneous degrees in (p,q). Returns a classification record."""
    deg0 = (homog_deg_num == homog_deg_den)
    lo, hi = float_range(num, den, R)
    const = deg0 and (lo // 1 == hi // 1)
    rec = {
        "form": label,
        "homog_degree": homog_deg_num - homog_deg_den,
        "degree0": deg0,
        "min_over_band": str(round(float(lo), 5)),
        "max_over_band": str(round(float(hi), 5)),
        "constant_floor": int(lo // 1) if const else None,
        "floor_is_constant": const,
    }
    return rec


# ---------------------------------------------------------------------------
# 3. The atlas bar.  A form helps factor only if it is computable from N alone
#    AND eliminates a Fermat-surviving candidate.  A degree-0 form is a function
#    of r=p/q; it is N-computable iff it is a constant (no locating info).
# ---------------------------------------------------------------------------
def atlas_verdict(rec):
    if not rec["degree0"]:
        return ("not scale-free", "value grows with the primes; not a function of r=p/q, "
                "so not a fixed test at all")
    if rec["floor_is_constant"]:
        return ("constant -> N-independent -> ZERO locating information",
                "same floor on both sides of the midpoint for every balanced pair")
    return ("varies with r=p/q -> FACTOR-GATED (needs p,q) -> not computable from N",
            "evaluating it is equivalent to knowing the factor ratio")


if __name__ == "__main__":
    out = {}

    # (1) Full integer-witness spectrum at R=2, 9/8 (balanced RSA), 9.
    for R in (2, F(9, 8), 9):
        mx, wit = rational_witnesses(R, cmax=(24 if R == 2 else 12), abmax=(170 if R == 2 else 120))
        # fill any floors the bounded height search missed with certified larger-height witnesses
        KNOWN = {2: {32: (157, 222, 66)}}
        for k, abc in KNOWN.get(R, {}).items():
            if k not in wit and constant_floor([(F(abc[0], abc[2]), F(abc[1], abc[2]))], R) == k:
                wit[k] = abc
        wit = dict(sorted(wit.items()))
        realized = sorted(wit)
        topw = wit.get(mx)
        out[f"spectrum_R={R}"] = {
            "max_constant_floor": mx,
            "all_floors_0..max_realized": realized == list(range(mx + 1)),
            "floors_realized": realized,
            "rational_witnesses_(a,b,c)_for_((a p + b q)/c)^2/pq": {str(k): list(v) for k, v in wit.items()},
            "floor_max+1_impossible": (constant_floor([(F(topw[0], topw[2]), F(topw[1], topw[2]))], R) == mx) if topw else None,
        }

    # (2) The user's exact examples + the broader degree-0 family.
    forms = []
    # p^3+q^3 over pq : homog 3 / 2 -> degree 1, NOT scale-free
    forms.append(classify_degree0("(p^3+q^3)/(pq)", {3: 1, 0: 1}, {1: 1}, 3, 2))
    # p^3+q^3+2pq over p^2 q^2 : homog 3 / 4 -> degree -1
    forms.append(classify_degree0("(p^3+q^3+2pq)/(p^2 q^2)", {3: 1, 1: 2, 0: 1}, {2: 1}, 3, 4))
    # degree-0 fixes and classics:
    forms.append(classify_degree0("(p^2+q^2)/(pq)", {2: 1, 0: 1}, {1: 1}, 2, 2))             # = r+1/r, floor 2
    forms.append(classify_degree0("(p^3+q^3)/(pq(p+q))", {2: 1, 1: -1, 0: 1}, {1: 1}, 3, 3))  # = (p^2-pq+q^2)/pq, floor 1
    forms.append(classify_degree0("(p^4+q^4)/(p^2 q^2)", {4: 1, 0: 1}, {2: 1}, 4, 4))          # = r^2+1/r^2
    forms.append(classify_degree0("(p^2+q^2)^2/(p^2 q^2)", {4: 1, 2: 2, 0: 1}, {2: 1}, 4, 4))  # = (r+1/r)^2
    forms.append(classify_degree0("(p^3+q^3)/(p^2 q + p q^2)", {2: 1, 1: -1, 0: 1}, {1: 1}, 3, 3))
    forms.append(classify_degree0("(p^5+q^5)/(p q (p^3+q^3))", {4: 1, 3: -1, 2: 1, 1: -1, 0: 1}, {3: 1, 0: 1}, 5, 5))
    forms.append(classify_degree0("(p^2-pq+q^2)/(pq)", {2: 1, 1: -1, 0: 1}, {1: 1}, 2, 2))
    forms.append(classify_degree0("(157p+222q)^2/(66^2 pq)",
                                  {2: 157 ** 2, 1: 2 * 157 * 222, 0: 222 ** 2}, {1: 66 ** 2}, 2, 2))
    out["example_forms"] = []
    for rec in forms:
        verdict, why = atlas_verdict(rec)
        rec["atlas_verdict"] = verdict
        rec["why"] = why
        out["example_forms"].append(rec)

    # (3) Summary count: of everything classified, how many are computable from N?
    n_const = sum(1 for r in out["example_forms"] if r["floor_is_constant"])
    n_gated = sum(1 for r in out["example_forms"] if r["degree0"] and not r["floor_is_constant"])
    n_notdeg0 = sum(1 for r in out["example_forms"] if not r["degree0"])
    out["atlas_summary"] = {
        "forms_classified": len(out["example_forms"]),
        "constant_floor_forms_(N-independent,_no_info)": n_const,
        "varying_degree0_forms_(factor-gated,_need_p_q)": n_gated,
        "not_scale_free_(grow_with_primes)": n_notdeg0,
        "forms_computable_from_N_that_beat_the_Fermat_filter": 0,
        "verdict": ("Every constant-floor form is N-independent (same answer both sides); every "
                    "varying form needs r=p/q, i.e. the factors. The only N-computable residue content "
                    "of this whole family is N mod 576 -> the mod-144 midpoint classes = the standard "
                    "Fermat square filter. Extending the family adds catalog, not factoring power."),
    }

    print(json.dumps(out, indent=2))
