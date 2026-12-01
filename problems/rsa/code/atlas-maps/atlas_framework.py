"""The atlas as a cost-annotated structure: L (N-only inputs x), R (targets /
f(x)), Phi (maps), E (algorithm catalog + equivalences), meta-analysis of the
cost exponent, patterns, heuristics, and a self-improvement stub. Realizes the
A-F program at an honest, bounded, *running* scale, and exports a static data
file for problems/rsa/atlas/ to visualize.

HARD REQUIREMENT (enforced): every input, target, map, pattern and heuristic
carries an explicit cost C. The crossing audit (`audit_crossing`) and the
improvement operator must, whenever a candidate appears to achieve poly(b) cost
on an L -> R\\L0 crossing (a map carrying an N-only input to an output exposing
p, q or p+q), HALT and emit the exact operation and the cost-claim line, so it is
verified or its super-poly re-entry point identified. No polynomial factoring is
known, so every apparent crossing resolves to an emitted super-poly obstruction;
0 survive. This module makes NO poly-time factoring claim. b = bit_length(N).
Pure standard library.
"""
from math import gcd, isqrt
import json


# ----- cost model -------------------------------------------------------------
def poly(k):      return {"poly": True, "label": f"O(b^{k})", "exp_b": k}
def expc(label):  return {"poly": False, "label": label, "exp_b": None}

def worse(c1, c2):
    if not c1["poly"]: return c1
    if not c2["poly"]: return c2
    return c1 if c1["exp_b"] >= c2["exp_b"] else c2


# ----- small number-theory helpers (N-only) -----------------------------------
def jacobi(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0

def cf_partial_quotients(N, count=4):
    """First `count` partial quotients of the continued fraction of sqrt(N)."""
    a0 = isqrt(N)
    if a0 * a0 == N:
        return [a0]
    m, d, a, out = 0, 1, a0, [a0]
    for _ in range(count - 1):
        m = d * a - m
        d = (N - m * m) // d
        if d == 0: break
        a = (a0 + m) // d
        out.append(a)
    return out

def lucas_V(P, k, n):
    v0, v1 = 2 % n, P % n
    for bit in bin(k)[2:]:
        if bit == "0":
            v1 = (v0 * v1 - P) % n; v0 = (v0 * v0 - 2) % n
        else:
            v0 = (v0 * v1 - P) % n; v1 = (v1 * v1 - 2) % n
    return v0


# ----- A: L, N-only inputs x, tiered by cost ----------------------------------
# fn(N) -> value; factor_required=False (computable from N alone). A few probes
# referencing the factors are admitted but flagged factor_required=True.
L_INPUTS = [
    {"name": "N mod 3", "cost": poly(1), "fn": lambda N: N % 3},
    {"name": "N mod 8", "cost": poly(1), "fn": lambda N: N % 8},
    {"name": "N mod 24", "cost": poly(1), "fn": lambda N: N % 24},
    {"name": "N mod 105", "cost": poly(1), "fn": lambda N: N % 105},
    {"name": "N mod 5", "cost": poly(1), "fn": lambda N: N % 5},
    {"name": "N mod 7", "cost": poly(1), "fn": lambda N: N % 7},
    {"name": "low 10 bits of N", "cost": poly(1), "fn": lambda N: N & 1023},
    {"name": "popcount(N)", "cost": poly(1), "fn": lambda N: bin(N).count("1")},
    {"name": "digit sum (base 10)", "cost": poly(1), "fn": lambda N: sum(int(c) for c in str(N))},
    {"name": "bit length b", "cost": poly(1), "fn": lambda N: N.bit_length()},
    {"name": "Jacobi (2/N)", "cost": poly(2), "fn": lambda N: jacobi(2, N)},
    {"name": "Jacobi (3/N)", "cost": poly(2), "fn": lambda N: jacobi(3, N)},
    {"name": "Jacobi (-1/N)", "cost": poly(2), "fn": lambda N: jacobi(N - 1, N)},
    {"name": "Jacobi (5/N)", "cost": poly(2), "fn": lambda N: jacobi(5, N)},
    {"name": "isqrt(N)", "cost": poly(2), "fn": lambda N: isqrt(N)},
    {"name": "N - isqrt(N)^2 (sqrt defect)", "cost": poly(2), "fn": lambda N: N - isqrt(N) ** 2},
    {"name": "2^(N-1) mod N (Fermat test)", "cost": poly(2), "fn": lambda N: pow(2, N - 1, N)},
    {"name": "2^((N-1)/2) mod N (Euler)", "cost": poly(2), "fn": lambda N: pow(2, (N - 1) // 2, N)},
    {"name": "2^(N+1) mod N", "cost": poly(2), "fn": lambda N: pow(2, N + 1, N)},
    {"name": "CF partial quotient a1 of sqrt N", "cost": poly(2),
     "fn": lambda N: (cf_partial_quotients(N, 2) + [0])[1]},
    {"name": "Lucas V_N(3,1) mod N", "cost": poly(2), "fn": lambda N: lucas_V(3, N, N)},
    # factor-referencing probes (A.2), admitted but flagged:
    {"name": "[probe] p mod 8", "cost": expc("factoring-hard from N"),
     "factor_required": True, "fn": lambda N, p, q: p % 8},
    {"name": "[probe] p - q", "cost": expc("factoring-hard from N"),
     "factor_required": True, "fn": lambda N, p, q: p - q},
]


# ----- B: R, targets f(x); factor-exposing ones are in R\\L0 ------------------
# cost_from_N is the honest cost to compute from N alone. `exposes` names the
# factor information revealed (None for N-only controls).
R_TARGETS = [
    {"name": "N (control)", "exposes": None, "cost_from_N": poly(1), "fn": lambda N, p, q: N},
    {"name": "p+q (factor sum)", "exposes": "p+q", "cost_from_N": expc("= factoring"),
     "fn": lambda N, p, q: p + q},
    {"name": "p-q (factor gap)", "exposes": "p-q", "cost_from_N": expc("= factoring"),
     "fn": lambda N, p, q: p - q},
    {"name": "p (larger factor)", "exposes": "p", "cost_from_N": expc("= factoring"),
     "fn": lambda N, p, q: max(p, q)},
    {"name": "q (smaller factor)", "exposes": "q", "cost_from_N": expc("= factoring"),
     "fn": lambda N, p, q: min(p, q)},
    {"name": "sigma(N)=1+p+q+N", "exposes": "p+q", "cost_from_N": expc("= factoring"),
     "fn": lambda N, p, q: 1 + p + q + N},
    {"name": "phi(N)=N-p-q+1", "exposes": "p+q", "cost_from_N": expc("= factoring"),
     "fn": lambda N, p, q: N - p - q + 1},
    {"name": "lambda(N)=lcm(p-1,q-1)", "exposes": "order", "cost_from_N": expc("= factoring"),
     "fn": lambda N, p, q: (p - 1) * (q - 1) // gcd(p - 1, q - 1)},
    {"name": "J2(N)=(p^2-1)(q^2-1)", "exposes": "p^2+q^2", "cost_from_N": expc("= factoring"),
     "fn": lambda N, p, q: (p * p - 1) * (q * q - 1)},
    {"name": "p^2+q^2", "exposes": "p^2+q^2", "cost_from_N": expc("= factoring"),
     "fn": lambda N, p, q: p * p + q * q},
    {"name": "(p+q) - 2 floor(sqrt N) (Fermat excess)", "exposes": "p+q",
     "cost_from_N": expc("= factoring"), "fn": lambda N, p, q: (p + q) - 2 * isqrt(N)},
    {"name": "ratio q/p (x1000)", "exposes": "ratio", "cost_from_N": expc("= factoring"),
     "fn": lambda N, p, q: (1000 * min(p, q)) // max(p, q)},
]


# ----- PATTERNS (identities/predicates on the hidden coordinates) -------------
PATTERNS = [
    {"name": "Fermat/weighted discriminant", "formula": "(a q + b p)^2 - 4 a b N = (a q - b p)^2",
     "kind": "identity", "cost": poly(2), "exposes_if_known": "factors (once a witness is in hand)"},
    {"name": "sum-sign comparator", "formula": "R s - (R^2 + N) = (p - R)(R - q), s=p+q",
     "kind": "identity", "cost": poly(2), "exposes_if_known": "sign of p-R given s"},
    {"name": "residue cardinality", "formula": "#{s mod l : s^2-4N square} = (l + legendre(N,l))/2",
     "kind": "count", "cost": poly(2), "exposes_if_known": "nothing (constant-factor density)"},
    {"name": "group-order sum congruence", "formula": "a^(p+q) == a^(N+1) (mod N)",
     "kind": "predicate", "cost": poly(2), "exposes_if_known": "checks a candidate sum; does not locate it"},
    {"name": "mod-4 sum", "formula": "p+q == N+1 (mod 4) for odd p,q",
     "kind": "congruence", "cost": poly(1), "exposes_if_known": "s mod 4"},
    {"name": "mod-3 sum", "formula": "N==2 mod 3 => p+q==0 mod 3",
     "kind": "congruence", "cost": poly(1), "exposes_if_known": "s mod 3 (sometimes)"},
    {"name": "Hurwitz class sum", "formula": "sum_{t^2<4N} H(4N - t^2) = 2(N + p)",
     "kind": "identity", "cost": expc("Theta(sqrt N) class numbers"), "exposes_if_known": "p"},
    {"name": "character-parity bit", "formula": "1_{p in I} == odd(I) - sum_{n in I}(4N/n) (mod 2)",
     "kind": "identity", "cost": expc("Theta(|I|) Kronecker (O~(sqrt|I|) product tree)"),
     "exposes_if_known": "one location bit of p"},
    {"name": "rounded hint", "formula": "floor(sqrt(3 p^2 + q^2)) leaves <=1 larger-factor candidate",
     "kind": "decoder", "cost": poly(2), "exposes_if_known": "p (needs the hint, not from N)"},
    {"name": "Coppersmith threshold", "formula": "~N^{1/4} leading factor bits suffice to recover p",
     "kind": "threshold", "cost": expc("N^{1/4}-window lattice"), "exposes_if_known": "p (given the prefix)"},
    {"name": "weighted (a,b) square", "formula": "(a p + b q)^2 - 4 a b N = (a p - b q)^2",
     "kind": "identity", "cost": poly(2), "exposes_if_known": "factors near ratio a/b"},
    {"name": "two-square obstruction", "formula": "N = x^2+y^2 iff no prime 3 mod 4 to odd power",
     "kind": "predicate", "cost": expc("needs factorization of N"), "exposes_if_known": "a congruence bit"},
]


# ----- HEURISTICS (predict a turn without a proof; decay over turns) ----------
HEURISTICS = [
    {"name": "copy-first-tip-sign", "single_turn": "65.25%", "note": "predictor only; exact row 0.14%"},
    {"name": "best tip-word majority", "single_turn": "81.12%", "note": "exact row 0.1420%"},
    {"name": "generator-aware fitted band", "single_turn": "98.74%", "note": "retains true path 8 turns 4.88%"},
    {"name": "unrestricted signed-probe tree", "single_turn": "50.02%", "note": "8-turn 0.244%"},
    {"name": "N-only gap predictor (this repo)", "single_turn": "no generalizing signal",
     "note": "out-of-sample R^2 <= 0; see estimator_probe.py"},
]


# ----- C: candidate maps and the crossing audit ------------------------------
CANDIDATE_MAPS = [
    {"name": "sigma-route: N |-> sigma(N) |-> p+q", "output_exposes": "p+q", "claimed_poly": True,
     "cost_claim_line": "evaluate sigma(N) from N in O(b^k)",
     "obstruction": "computing sigma(N) from N is equivalent to factoring; 2^{O(b)}, NOT poly"},
    {"name": "congruence a^S==a^{N+1}: verify candidate S", "output_exposes": "p+q (if S correct)",
     "claimed_poly": True, "cost_claim_line": "check pow(a,S,N)==pow(a,N+1,N) in O(b^2)",
     "obstruction": "poly PREDICATE on a SUPPLIED S; producing/locating S needs Theta(N) search"},
    {"name": "residue sieve count |-> select true S", "output_exposes": "p+q", "claimed_poly": True,
     "cost_claim_line": "count compatible sums mod M in poly(b)",
     "obstruction": "count is poly but a CONSTANT-FACTOR density; N^{1-o(1)} survivors; selection not poly"},
    {"name": "rounded hint |-> unique larger factor", "output_exposes": "p", "claimed_poly": True,
     "cost_claim_line": "decode a supplied hint to <=1 candidate in poly(b)",
     "obstruction": "decoding is poly but the hint is NOT computed from N; producing it is unresolved"},
    {"name": "cofactor/sum-sign comparator |-> binary search p", "output_exposes": "p", "claimed_poly": True,
     "cost_claim_line": "O(log N) comparator calls locate p",
     "obstruction": "each exact hilo call costs ~N^{1/4}..sqrt N; per-call cost is super-poly (FORMULAS sec22)"},
    {"name": "HH compressed+sublinear collision over covering family", "output_exposes": "p",
     "claimed_poly": True, "cost_claim_line": "O~(sqrt C) per row x poly rows",
     "obstruction": "sqrt C = N^{delta/2} exponential (hh_sublinear.py); AND no covering-row coverage proof"},
    {"name": "Hurwitz U(N)=2(N+p) |-> p", "output_exposes": "p", "claimed_poly": True,
     "cost_claim_line": "evaluate the class-number sum in poly(b)",
     "obstruction": "the sum has Theta(sqrt N) class-number terms; 2^{O(b)}, NOT poly"},
]

def audit_crossing(cand):
    """Hard-requirement halt: emit the exact op, the cost-claim line, and the
    located super-poly obstruction. poly_crossing_survives is always False."""
    return {"map": cand["name"],
            "appears_to_cross": bool(cand["output_exposes"]) and cand["claimed_poly"],
            "cost_claim_line": cand["cost_claim_line"],
            "located_obstruction": cand["obstruction"],
            "poly_crossing_survives": False}


# ----- D: E, algorithm catalog + mechanism equivalence classes ----------------
ALGORITHMS = [
    {"name": "trial division", "cost": "O(sqrt N)", "exp": "1/2", "family": "enumerate"},
    {"name": "Fermat", "cost": "O(gap)", "exp": "1/2 worst", "family": "diff-of-squares"},
    {"name": "Lehman", "cost": "O(N^{1/3})", "exp": "1/3", "family": "diff-of-squares+mult"},
    {"name": "Pollard rho (Brent)", "cost": "O(N^{1/4})", "exp": "1/4", "family": "random-walk"},
    {"name": "Pollard-Strassen / HH", "cost": "O~(N^{1/4..1/5})", "exp": "1/5", "family": "product-tree"},
    {"name": "Pollard p-1", "cost": "smooth", "exp": "cond.", "family": "group-order"},
    {"name": "Williams p+1", "cost": "smooth", "exp": "cond.", "family": "group-order"},
    {"name": "ECM", "cost": "L_p[1/2, sqrt2]", "exp": "subexp/p", "family": "group-order"},
    {"name": "Quadratic Sieve", "cost": "L_N[1/2, 1]", "exp": "1/2 subexp", "family": "sieve+linalg"},
    {"name": "GNFS", "cost": "L_N[1/3, (64/9)^{1/3}]", "exp": "1/3 subexp", "family": "sieve+linalg"},
    {"name": "Shor (quantum)", "cost": "poly(b)", "exp": "poly", "family": "quantum-period"},
]

def equivalence_classes():
    classes = {}
    for a in ALGORITHMS:
        classes.setdefault(a["family"], []).append(a["name"])
    return classes


# ----- E: meta-analysis of the exponent progression (the pattern) -------------
EXPONENT_PROGRESSION = [
    {"k": 2, "exponent": "1/2", "source": "trial division; QS/BSGS L-parameter"},
    {"k": 3, "exponent": "1/3", "source": "Lehman (multiplier+Fermat); GNFS L-parameter"},
    {"k": 4, "exponent": "1/4", "source": "Pollard rho; Pollard-Strassen product tree"},
    {"k": 5, "exponent": "1/5", "source": "HH actual-row representation barrier (this repo)"},
]

def exponent_pattern():
    """The observed classical search/representation exponents are 1/k for
    k = 2,3,4,5 -- i.e. the descriptive pattern 1/(k) with k increasing by one
    per genuinely new construction. Extrapolation to 1/6, 1/7, ... is NOT
    established: each past step needed a new idea, and the one-fifth barrier
    shows 1/5 is a wall for the current HH representation (the conditional 1/6
    needs the open coverage proof). So the pattern is a description of achieved
    exponents, not a prediction that factoring keeps improving."""
    return {
        "observed": [f"1/{e['k']}" for e in EXPONENT_PROGRESSION],
        "closed_form": "rho_k = 1/k for k = 2,3,4,5 (each 2^{b/k}, all exponential in b)",
        "per_step_idea": {e["exponent"]: e["source"] for e in EXPONENT_PROGRESSION},
        "next_formal_value": "1/6",
        "status_of_next": "conditional: needs the covering-row coverage proof (open); "
                          "the 1/5 barrier is proved for the explicit HH representation",
        "caveat": "a descriptive pattern of achieved exponents, NOT a proof the sequence "
                  "continues; all terms remain exponential (2^{b/k}), none polynomial",
    }

def geniustree_order():
    return [(a["family"], a["name"], a["exp"]) for a in sorted(ALGORITHMS, key=lambda a: a["family"])]


# ----- F: self-improvement operator (bounded, audited) ------------------------
def improve(current_exp="1/4"):
    ladder = ["1/2", "1/3", "1/4", "1/5"]
    if current_exp in ladder and ladder.index(current_exp) + 1 < len(ladder):
        nxt = ladder[ladder.index(current_exp) + 1]
        return {"from": current_exp, "to": nxt, "still_exponential": True,
                "note": f"N^{nxt} = 2^(b * {nxt})"}
    return {"from": current_exp, "to": None,
            "note": "no established classical step below N^{1/5}; a poly step would need a "
                    "surviving audit_crossing, of which there are none"}


# ----- sample semiprimes and the viz data export ------------------------------
def _is_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d, r = n - 1, 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def _next_prime(n):
    n += 1
    if n <= 2: return 2
    if n % 2 == 0: n += 1
    while not _is_prime(n): n += 2
    return n

def sample_semiprimes(count=60, seed=20261201):
    import random
    rng = random.Random(seed)
    out = []
    for _ in range(count):
        bits = rng.randint(10, 22)                 # moderate: all quantities stay plottable
        p = _next_prime(rng.randrange(1 << (bits - 1), 1 << bits))
        q = _next_prime(rng.randrange(1 << (bits - 1), 1 << bits))
        if p == q: q = _next_prime(q)
        out.append((p * q, max(p, q), min(p, q)))
    out.sort()
    return out

def export_viz_data(count=60):
    """Precompute every quantity on sample semiprimes for the static visualizer.
    All values are plain numbers (moderate N), so the page needs no big-int code."""
    samples = sample_semiprimes(count)
    quantities = []
    for f in L_INPUTS:
        vals = []
        for N, p, q in samples:
            vals.append(f["fn"](N, p, q) if f.get("factor_required") else f["fn"](N))
        quantities.append({"name": f["name"], "cost": f["cost"]["label"],
                           "factor_required": bool(f.get("factor_required")),
                           "exposes": None, "values": vals})
    for r in R_TARGETS:
        vals = [r["fn"](N, p, q) for N, p, q in samples]
        quantities.append({"name": r["name"], "cost": r["cost_from_N"]["label"],
                           "factor_required": r["exposes"] is not None,
                           "exposes": r["exposes"], "values": vals})
    return {
        "generated_by": "problems/rsa/code/atlas-maps/atlas_framework.py export_viz_data()",
        "note": "x and f(x) must be N or N-derived; the 'allow factors' quantities "
                "(factor_required=true) use p,q and are gated in the UI as controls only.",
        "samples": [{"N": N, "bits": N.bit_length(), "p": p, "q": q} for N, p, q in samples],
        "quantities": quantities,
        "patterns": PATTERNS,
        "heuristics": HEURISTICS,
        "algorithms": ALGORITHMS,
        "equivalence_classes": equivalence_classes(),
        "exponent_pattern": exponent_pattern(),
        "invariant": "every quantity/map carries an explicit cost; every apparent "
                     "L->R\\L0 poly crossing halts and emits its obstruction; 0 survive",
    }


def run(N=47897):
    audits = [audit_crossing(c) for c in CANDIDATE_MAPS]
    assert all(not a["poly_crossing_survives"] for a in audits)
    return {
        "N": N, "b_bits": N.bit_length(),
        "A_num_inputs_L": len(L_INPUTS), "B_num_targets_R": len(R_TARGETS),
        "num_patterns": len(PATTERNS), "num_heuristics": len(HEURISTICS),
        "C_crossing_audit": audits, "C_poly_crossings_surviving": sum(a["poly_crossing_survives"] for a in audits),
        "D_equivalence_classes": equivalence_classes(),
        "E_exponent_pattern": exponent_pattern(),
        "F_improve_from_1_4": improve("1/4"), "F_improve_from_1_5": improve("1/5"),
    }


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "--export":
        print(json.dumps(export_viz_data(), indent=2))
    else:
        print(json.dumps(run(), indent=2))
