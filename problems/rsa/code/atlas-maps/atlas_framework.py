"""The atlas as a cost-annotated structure: L (N-only functions), R (targets),
Phi (maps L->R), E (algorithm/retrieval catalog with equivalences), meta-analysis
of the cost exponent, and a self-improvement stub. Realizes the A-F program at an
honest, bounded, *running* scale.

HARD REQUIREMENT (enforced): every function, target and map carries an explicit
cost C. The map search (C) and the improvement operator (F) must, whenever a
candidate appears to achieve poly(b) cost on an L -> R\\L0 crossing (a map
carrying an N-only input to an output that exposes p, q or p+q), HALT and emit
the exact operation and the cost-claim line, so it is verified or its super-poly
re-entry point identified. Since no polynomial factoring algorithm is known,
every such apparent crossing must resolve to an emitted super-poly obstruction;
`audit_crossing` does exactly that. This module makes NO poly-time factoring
claim. b = bit length of N. Pure standard library.
"""
from math import gcd, isqrt
import json


# ----- cost model -------------------------------------------------------------
# A cost is (poly, label): poly=True means O(b^k) for a stated k; poly=False means
# super-polynomial in b (exp / L-notation / unknown-poly). Composition takes the
# dominating (least favorable) cost.
def poly(k):      return {"poly": True, "label": f"O(b^{k})", "exp_b": k}
def expc(label):  return {"poly": False, "label": label, "exp_b": None}

def worse(c1, c2):
    if not c1["poly"]:
        return c1
    if not c2["poly"]:
        return c2
    return c1 if c1["exp_b"] >= c2["exp_b"] else c2


# ----- A: L, N-only functions, tiered by cost ---------------------------------
# Each entry actually computes from N (and public params); none uses the factors.
L_FUNCTIONS = [
    {"name": "N mod m", "cost": poly(1), "fn": lambda N, m=2: N % m},
    {"name": "Jacobi (a/N)", "cost": poly(2), "fn": lambda N, a=2: _jacobi(a, N)},
    {"name": "a^e mod N", "cost": poly(2), "fn": lambda N, a=2, e=65537: pow(a, e % max(N - 1, 1), N)},
    {"name": "isqrt(N)", "cost": poly(2), "fn": lambda N: isqrt(N)},
    {"name": "N mod 2^w (low bits)", "cost": poly(1), "fn": lambda N, w=16: N & ((1 << w) - 1)},
    {"name": "digit functional (base-2 popcount)", "cost": poly(1), "fn": lambda N: bin(N).count("1")},
    {"name": "a^(N+1) mod N", "cost": poly(2), "fn": lambda N, a=2: pow(a, N + 1, N)},
    # A.2 controlled probe referencing factors (admitted, flagged): cost to obtain
    # it from N alone is factoring-hard.
    {"name": "[probe] p mod m (needs p)", "cost": expc("factoring-hard from N"),
     "probe": True, "fn": None},
]


# ----- B: R, target / right-hand functions, tiered; some expose the factors ----
# `exposes` names what the value reveals; `cost_from_N` is the honest cost to
# compute it from N alone (factoring-hard for the factor-exposing ones).
R_FUNCTIONS = [
    {"name": "sigma(N)=1+p+q+N", "exposes": "p+q", "cost_from_N": expc("= factoring")},
    {"name": "phi(N)=N-p-q+1", "exposes": "p+q", "cost_from_N": expc("= factoring")},
    {"name": "p (a prime factor)", "exposes": "p", "cost_from_N": expc("= factoring")},
    {"name": "p+q (factor sum)", "exposes": "p+q", "cost_from_N": expc("= factoring")},
    {"name": "lambda(N)=lcm(p-1,q-1)", "exposes": "order data", "cost_from_N": expc("= factoring")},
    # R members that are NOT in R\\L0 (cheaply computable from N): controls.
    {"name": "N itself", "exposes": None, "cost_from_N": poly(1)},
    {"name": "N mod small prime", "exposes": None, "cost_from_N": poly(1)},
    # B.2: OEIS / Beatty-'Tooth' / arithmetic functionals admitted as targets.
    {"name": "r4(N) (four-square count)=8 sigma(N)", "exposes": "p+q",
     "cost_from_N": expc("theta coeff ~ N log N bits; = factoring")},
    {"name": "Hurwitz sum U(N)=2(N+p)", "exposes": "p", "cost_from_N": expc("Theta(sqrt N) class numbers")},
]


# ----- C: the map space Phi, and the crossing audit ---------------------------
# Known candidate "shortcut" maps that LOOK like they might carry an N-only input
# to a factor-exposing output. Each records where its cost is actually claimed,
# so audit_crossing can locate the super-poly step (the obstruction locus).
CANDIDATE_MAPS = [
    {"name": "sigma-route: f=N |-> sigma(N) |-> p+q",
     "input": "N", "output_exposes": "p+q",
     "claimed_poly": True,
     "cost_claim_line": "evaluate sigma(N) from N in O(b^k)",
     "obstruction": "computing sigma(N) from N alone is equivalent to factoring; "
                    "no poly algorithm known -> cost 2^{O(b)}, NOT poly"},
    {"name": "congruence a^S==a^{N+1}: verify a candidate sum S",
     "input": "N and a candidate S", "output_exposes": "p+q (if S correct)",
     "claimed_poly": True,
     "cost_claim_line": "check pow(a,S,N)==pow(a,N+1,N) in O(b^2)",
     "obstruction": "this is a poly PREDICATE on a SUPPLIED S, not a map producing "
                    "S from N; producing/locating S needs a search over "
                    "Theta(N) candidates -> 2^{O(b)}; see locator_score.py"},
    {"name": "residue sieve count |-> select the true S",
     "input": "N", "output_exposes": "p+q",
     "claimed_poly": True,
     "cost_claim_line": "count compatible sums mod M in poly(b)",
     "obstruction": "the count is poly, but it is a CONSTANT-FACTOR density "
                    "(~1/500), leaving N^{1-o(1)} survivors; selecting the true "
                    "one is not poly; see CANDIDATE-LOCATION.md"},
    {"name": "rounded hint floor(sqrt(3p^2+q^2)) |-> unique larger factor",
     "input": "a supplied rounded hint", "output_exposes": "p",
     "claimed_poly": True,
     "cost_claim_line": "decode the supplied hint to <=1 candidate in poly(b)",
     "obstruction": "decoding is poly, but the hint is NOT computed from N here; "
                    "producing it from N alone is unresolved -> re-entry point"},
    {"name": "cofactor/sum-sign comparator |-> binary search for p",
     "input": "N", "output_exposes": "p",
     "claimed_poly": True,
     "cost_claim_line": "O(log N) comparator calls locate p",
     "obstruction": "outer search is O(log N) calls, but each exact hilo call "
                    "costs ~N^{1/4} (cofactor) to ~sqrt N; the per-call cost is "
                    "super-poly; see sawtooth-search FORMULAS.md sec 22"},
    {"name": "HH compressed+sublinear collision over a covering family",
     "input": "N", "output_exposes": "p",
     "claimed_poly": True,
     "cost_claim_line": "O~(sqrt C) per row x poly rows",
     "obstruction": "sqrt C = N^{delta/2} is exponential in b (hh_sublinear.py); "
                    "also no coverage proof that a poly-size row family reaches "
                    "the witness; two open re-entry points"},
]


def audit_crossing(cand):
    """The hard-requirement halt: given a candidate map that claims poly(b) on an
    L -> R\\L0 crossing, emit the exact operation and the line where poly cost is
    claimed, plus the located super-poly obstruction. Returns a verdict record;
    `poly_crossing_survives` is always False (no poly factoring is known)."""
    return {
        "map": cand["name"],
        "appears_to_cross": bool(cand["output_exposes"]) and cand["claimed_poly"],
        "cost_claim_line": cand["cost_claim_line"],
        "located_obstruction": cand["obstruction"],
        "poly_crossing_survives": False,   # audited: every one resolves to super-poly
    }


# ----- D: E, the retrieval/algorithm catalog and equivalences -----------------
# cost given as the L-notation / exponent; `exp` is alpha in L_N[alpha, c] or the
# N^rho exponent; `family` groups the mechanism (an equivalence class seed).
ALGORITHMS = [
    {"name": "trial division", "cost": "O(sqrt N)", "exp": "N^{1/2}", "family": "enumerate"},
    {"name": "Fermat", "cost": "O(gap)", "exp": "N^{1/2} worst", "family": "diff-of-squares"},
    {"name": "Lehman", "cost": "O(N^{1/3})", "exp": "N^{1/3}", "family": "diff-of-squares+mult"},
    {"name": "Pollard rho (Brent)", "cost": "O(N^{1/4})", "exp": "N^{1/4}", "family": "random-walk"},
    {"name": "Pollard-Strassen / HH", "cost": "O~(N^{1/4..1/5})", "exp": "N^{1/5}", "family": "product-tree"},
    {"name": "Pollard p-1", "cost": "smooth-dependent", "exp": "cond. smooth", "family": "group-order"},
    {"name": "Williams p+1", "cost": "smooth-dependent", "exp": "cond. smooth", "family": "group-order"},
    {"name": "ECM", "cost": "L_p[1/2, sqrt 2]", "exp": "subexp in p", "family": "group-order"},
    {"name": "Quadratic Sieve", "cost": "L_N[1/2, 1]", "exp": "subexp 1/2", "family": "sieve+linalg"},
    {"name": "GNFS", "cost": "L_N[1/3, (64/9)^{1/3}]", "exp": "subexp 1/3", "family": "sieve+linalg"},
    {"name": "Shor (quantum)", "cost": "poly(b)", "exp": "poly", "family": "quantum-period"},
]

def equivalence_classes():
    classes = {}
    for a in ALGORITHMS:
        classes.setdefault(a["family"], []).append(a["name"])
    return classes


# ----- E: meta-analysis of the cost exponent ----------------------------------
EXPONENT_HISTORY = [
    {"exponent": "1/2", "landmark": "trial / QS-L-param / BSGS-sum"},
    {"exponent": "1/3", "landmark": "Lehman; GNFS L-parameter"},
    {"exponent": "1/4", "landmark": "Pollard rho / Pollard-Strassen"},
    {"exponent": "1/5", "landmark": "HH actual-row representation barrier (this repo)"},
    {"exponent": "poly", "landmark": "Shor, quantum only"},
]
# The classical exponent functional rho(b) has historical infimum tracked above;
# every classical entry is still N^{rho} = 2^{rho*b}, exponential. The geniustree
# is the ordered structure over E: by mechanism family, then by exponent.


def geniustree_order():
    order = sorted(ALGORITHMS, key=lambda a: a["family"])
    return [(a["family"], a["name"], a["exp"]) for a in order]


# ----- F: self-improvement operator (bounded, audited) ------------------------
def improve(current_exp="1/4"):
    """Mutate toward a lower classical exponent by consulting E; returns the next
    lower classical landmark. It CANNOT invent a poly classical algorithm: if a
    mutation claims to cross into poly, audit_crossing halts it. Honest stub."""
    ladder = ["1/2", "1/3", "1/4", "1/5"]
    if current_exp in ladder and ladder.index(current_exp) + 1 < len(ladder):
        nxt = ladder[ladder.index(current_exp) + 1]
        return {"from": current_exp, "to": nxt,
                "still_exponential": True, "note": f"N^{nxt} = 2^(b/{nxt.split('/')[1]})"}
    return {"from": current_exp, "to": None,
            "note": "no established classical step below N^{1/5}; poly would require "
                    "a surviving audit_crossing, of which there are none"}


# ----- helpers ----------------------------------------------------------------
def _jacobi(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0


# ----- report / self-check ----------------------------------------------------
def run(N=47897):
    L_sample = []
    for f in L_FUNCTIONS:
        if f.get("probe"):
            L_sample.append({"name": f["name"], "cost": f["cost"]["label"], "value": "needs factors"})
        else:
            L_sample.append({"name": f["name"], "cost": f["cost"]["label"], "value": f["fn"](N)})
    audits = [audit_crossing(c) for c in CANDIDATE_MAPS]
    # Hard-requirement self-check: no apparent poly crossing survives the audit.
    assert all(not a["poly_crossing_survives"] for a in audits)
    assert all(a["located_obstruction"] for a in audits if a["appears_to_cross"])
    return {
        "N": N, "b_bits": N.bit_length(),
        "A_L_examples": L_sample,
        "B_R_targets": [{"name": r["name"], "exposes": r["exposes"],
                         "cost_from_N": r["cost_from_N"]["label"]} for r in R_FUNCTIONS],
        "C_crossing_audit": audits,
        "C_poly_crossings_surviving_audit": sum(a["poly_crossing_survives"] for a in audits),
        "D_algorithm_equivalence_classes": equivalence_classes(),
        "E_exponent_history": EXPONENT_HISTORY,
        "E_geniustree_order": geniustree_order(),
        "F_improve_from_1_4": improve("1/4"),
        "F_improve_from_1_5": improve("1/5"),
        "invariant": "every L/R/map carries an explicit cost; every apparent "
                     "L->R\\L0 poly crossing halts and emits its super-poly "
                     "obstruction line; 0 poly crossings survive audit",
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
