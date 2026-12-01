"""Verify (or refute) the three "Found 2" catalogue claims, and build the
constant-floor equation-search tool. Honest cross-checks against prime scans and
against the existing power-sum-fibers results.

Claim 1: squared-distance on ordered coords (q,s,M,u) gives floor((p^2+q^2)/N)=2
         on 1<p/q<2, and a one-variable (A r + B + C/r) search certifies constant
         floors over the coordinate catalogue {p,q,s,p-q,M,u}.
Claim 2: p^2+q^2-2N=(p-q)^2 and (p-q)^2 == (N-1)^2 (mod 576) for primes >=5.
         [repo's power-sum-fibers already has M_2(N)=576*2^[N mod8 in {3,5}].]
Claim 3: #residues T=p^2+q^2 can take mod l = (|Q| + [N in Q] + [-N in Q])/2.
"""
from fractions import Fraction
from math import isqrt, gcd


def primes_up_to(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * len(sieve[i * i::i])
    return [i for i in range(n, -1, -1) if 0 <= i <= n and sieve[i]][::-1]


# ---- coordinate catalogue (linear forms in p,q), in the paper's dictionary order
COORDS = [("p", (1, 1, 1)),        # value = (ap*p + aq*q)/den ; stored (ap,aq,den)
          ("q", (0, 1, 1)),
          ("s", (1, 1, 1)),        # p+q
          ("p-q", (1, -1, 1)),
          ("M", (1, 1, 2)),        # (p+q)/2
          ("u", (1, -1, 2))]       # (p-q)/2
# fix tuples: (ap, aq, den)
COORDS = [("p", (1, 0, 1)), ("q", (0, 1, 1)), ("s", (1, 1, 1)),
          ("p-q", (1, -1, 1)), ("M", (1, 1, 2)), ("u", (1, -1, 2))]


def _val(form, p, q):
    ap, aq, den = form
    return (ap * p + aq * q) // den


def _diff_form(f1, f2):
    """f1 - f2 as a (coef_p, coef_q) Fraction pair."""
    a1, b1, d1 = f1; a2, b2, d2 = f2
    return (Fraction(a1, d1) - Fraction(a2, d2), Fraction(b1, d1) - Fraction(b2, d2))


def quad_form(c1, c2, c3, c4):
    """(c1-c2)^2 + (c3-c4)^2 = A p^2 + B pq + C q^2 ; return (A,B,C) as Fractions."""
    A = B = C = Fraction(0)
    for (al, be) in (_diff_form(c1, c2), _diff_form(c3, c4)):
        A += al * al; B += 2 * al * be; C += be * be
    return A, B, C


def constant_floor_certificate(A, B, C):
    """Does floor((A p^2+B pq+C q^2)/N) = floor(A r + B + C/r) stay constant on the
    OPEN interval 1<r<2 (r=p/q)? Return (is_constant, value or None).
    f has at most one interior critical point r*=sqrt(C/A); evaluate the open-interval
    image via r=1+eps, 2-eps and r* (attained), then compare floors."""
    A = float(A); B = float(B); C = float(C)
    f = lambda r: A * r + B + C / r
    eps = 1e-9
    pts = [f(1 + eps), f(2 - eps)]
    if A != 0 and C != 0 and (C / A) > 0:
        rc = (C / A) ** 0.5
        if 1 + eps < rc < 2 - eps:
            pts.append(f(rc))
    lo, hi = min(pts), max(pts)
    import math
    k = math.floor(lo)
    return (math.floor(lo) == math.floor(hi), k if math.floor(lo) == math.floor(hi) else None)


def claim1():
    # (a) Found 2 directly: floor((p^2+q^2)/N) on 1<p/q<2 using the (q,s,M,u) coords
    cq, cs, cM, cu = (dict(COORDS)["q"], dict(COORDS)["s"], dict(COORDS)["M"], dict(COORDS)["u"])
    A, B, C = quad_form(cq, cs, cM, cu)
    found2_form = (A, B, C)  # expect A=1,B=0,C=1  (since (q-s)^2+(M-u)^2=p^2+q^2)

    # (b) prime-pair scan over the paper's domain p<10000, 1<p/q<2.
    # "admissible" = both ODD (so M=(p+q)/2 and u=(p-q)/2 are integers).
    P = [p for p in primes_up_to(9999) if p >= 3]
    pairs = [(p, q) for p in P for q in P if q < p < 2 * q]
    # Found 2 on every admissible pair:
    found2_ok = all((p * p + q * q) // (p * q) == 2 for p, q in pairs)

    # (c) catalogue search: 15 ordered selections, 45 with all 3 pairings
    from itertools import combinations
    PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    forms = [f for _, f in COORDS]
    names = [n for n, _ in COORDS]
    ordered_const = 0            # natural pairing only (the "15")
    all_const = 0; all_total = 0  # all pairings (the "45")
    produce2_ordered = 0; produce2_all = 0
    detail = []
    for sel in combinations(range(6), 4):
        cs4 = [forms[i] for i in sel]
        # natural order pairing = PAIRINGS[0]
        for pi, ((a, b), (c, d)) in enumerate(PAIRINGS):
            A, B, C = quad_form(cs4[a], cs4[b], cs4[c], cs4[d])
            # ground truth via prime scan
            vals = {(_val(cs4[a], p, q) - _val(cs4[b], p, q)) ** 2 +
                    (_val(cs4[c], p, q) - _val(cs4[d], p, q)) ** 2
                    for p, q in pairs[:5000]}
            floors = {v // (p * q) for (v, (p, q)) in
                      zip([(_val(cs4[a], p, q) - _val(cs4[b], p, q)) ** 2 +
                           (_val(cs4[c], p, q) - _val(cs4[d], p, q)) ** 2 for p, q in pairs],
                          pairs)}
            is_const = len(floors) == 1
            cval = next(iter(floors)) if is_const else None
            cert, cert_val = constant_floor_certificate(A, B, C)
            assert cert == is_const and (not is_const or cert_val == cval), \
                ("certifier disagrees with scan", names, sel, pi, is_const, cval, cert, cert_val)
            all_total += 1
            if is_const:
                all_const += 1
                if cval == 2:
                    produce2_all += 1
            if pi == 0:
                if is_const:
                    ordered_const += 1
                    if cval == 2:
                        produce2_ordered += 1
                detail.append(("".join(f"({names[i]})" for i in sel), is_const, cval))
    return {
        "found2_quadform_(A,B,C)": tuple(str(x) for x in found2_form),
        "found2_equals_p2q2_over_N": found2_form == (Fraction(1), Fraction(0), Fraction(1)),
        "admissible_prime_pairs(p<10000)": len(pairs),
        "found2_holds_on_all_pairs": found2_ok,
        "ordered_selections": 15, "ordered_constant": ordered_const, "ordered_produce_2": produce2_ordered,
        "all_pairings_total": all_total, "all_pairings_constant": all_const, "all_pairings_produce_2": produce2_all,
        "certifier_matches_scan": True,
    }


def claim2():
    P = [p for p in primes_up_to(4000) if p >= 5]
    pairs = [(p, q) for p in P for q in P if q < p]
    # p^2+q^2-2N == (p-q)^2 exactly
    identity = all((p * p + q * q - 2 * p * q) == (p - q) ** 2 for p, q in pairs)
    # (p-q)^2 == (N-1)^2 (mod 576)
    mod576 = all(((p - q) ** 2 - (p * q - 1) ** 2) % 576 == 0 for p, q in pairs)
    # is 576 the LARGEST fixed modulus that works for all pairs? gcd of all differences
    g = 0
    for p, q in pairs:
        g = gcd(g, (p * q - 1) ** 2 - (p - q) ** 2)
    # midpoint filter M^2 == ((N+1)/2)^2 (mod 144) for odd N; survivor classes
    odd_pairs = [(p, q) for p, q in pairs if (p * q) % 2 == 1]
    mid144 = all(((p + q) // 2) ** 2 % 144 == (((p * q + 1) // 2) ** 2) % 144 for p, q in odd_pairs)
    # survivor classes of M mod 144 vs the M^2-N square test mod 144, across N mod 288
    def survivors_formula(Nmod288):
        rhs = ((Nmod288 + 1) // 2) ** 2 % 144 if Nmod288 % 2 == 1 else None
        return None if rhs is None else {M for M in range(144) if (M * M) % 144 == rhs}
    def survivors_squaretest(Nmod288):
        sq = {x * x % 144 for x in range(144)}
        return {M for M in range(144) if (M * M - Nmod288) % 144 in sq}
    counts, identical, formula_subset, counterexample = [], True, True, None
    for Nm in range(288):
        if Nm % 2 == 0:
            continue
        a = survivors_formula(Nm); b = survivors_squaretest(Nm)
        if a is None:
            continue
        counts.append(len(a))
        if a != b:
            identical = False
            if counterexample is None:
                extra = sorted(b - a)[:3]
                counterexample = {"N_mod_288": Nm, "formula_size": len(a),
                                  "squaretest_size": len(b), "in_squaretest_not_formula": extra}
        if not a <= b:
            formula_subset = False
    return {
        "p2+q2-2N==(p-q)^2": identity,
        "(p-q)^2==(N-1)^2 mod 576": mod576,
        "largest_fixed_modulus_gcd": g, "g_factored_576x": g // 576 if g % 576 == 0 else None,
        "midpoint M^2==((N+1)/2)^2 mod 144": mid144,
        "midpoint_survivor_class_counts": sorted(set(counts)),
        "midpoint_formula_==_squaretest_mod144": identical,
        "midpoint_formula_subset_of_squaretest": formula_subset,
        "midpoint_mismatch_example": counterexample,
        "note": ("repo power-sum-fibers sharpens 576 to M_2(N)=576*2^[N mod 8 in {3,5}] (=1152). "
                 "The midpoint formula M^2==((N+1)/2)^2 (from the 576 identity) is a SUBSET of the generic "
                 "M^2-N-square test, not identical: it is the single square ((N-1)/2)^2, so it is a STRONGER "
                 "sieve (the message's 'identical' is a slight overstatement)."),
    }


def claim3():
    def count_T_residues(ell, Nmod):
        # brute: p a unit, q = N * p^{-1} (so p*q == N mod ell); T = p^2+q^2; count distinct
        Ts = set()
        for p in range(1, ell):
            if gcd(p, ell) != 1:
                continue
            q = (Nmod * pow(p, -1, ell)) % ell
            Ts.add((p * p + q * q) % ell)
        return len(Ts)
    def formula(ell, Nmod):
        Q = {x * x % ell for x in range(1, ell)}         # nonzero squares
        inN = 1 if Nmod % ell in Q else 0
        inNeg = 1 if (-Nmod) % ell in Q else 0
        return (len(Q) + inN + inNeg) // 2
    checked = 0; ok = True; mism = []
    for ell in primes_up_to(199):
        if ell == 2:
            continue
        for Nmod in range(1, ell):          # N a nonzero product residue (unit)
            if gcd(Nmod, ell) != 1:
                continue
            c = count_T_residues(ell, Nmod); f = formula(ell, Nmod)
            checked += 1
            if c != f:
                ok = False; mism.append((ell, Nmod, c, f))
    # mod-5 crossing: N==2,3 mod5 -> single value T==0
    five = {Nmod: count_T_residues(5, Nmod) for Nmod in (1, 2, 3, 4)}
    # does any ell>=7 force a single value for some unit N?
    forces_single = []
    for ell in primes_up_to(199):
        if ell < 7:
            continue
        for Nmod in range(1, ell):
            if gcd(Nmod, ell) == 1 and formula(ell, Nmod) == 1:
                forces_single.append((ell, Nmod))
    return {
        "residue_count_formula_checked": checked,
        "formula_matches_bruteforce": ok, "mismatches": mism[:5],
        "mod5_counts_by_Nmod": five,
        "mod5_forces_single_when_N_in_{2,3}": five[2] == 1 and five[3] == 1,
        "primes>=7_that_force_single_value": forces_single[:10],
        "no_prime>=7_forces_single": len(forces_single) == 0,
    }


if __name__ == "__main__":
    import json
    print(json.dumps({"claim1_found2_and_search": claim1(),
                      "claim2_mod576_sieve": claim2(),
                      "claim3_residue_count": claim3()}, indent=2))
