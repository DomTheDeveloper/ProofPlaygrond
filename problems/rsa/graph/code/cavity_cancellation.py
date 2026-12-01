"""HALT check on the two exact floor-sum CANCELLATION identities: do they give a
sub-sqrt(D) counter for the CAVITY (factoring-relevant) quantity, or only for an
easier self-parallel band?

CLAIM 1 (variable offset). For integer poly P and integers 0<=E(x)<D:
    C = sum_x [ floor((P(x)+E(x))/D) - floor(P(x)/D) ]
      = sum_{j=1}^{Emax} #{ x<n : P(x) == -j (mod D) and E(x) >= j }.
Exact reindexing: floor((P+E)/D)-floor(P/D) = #{ j in [1,E] : D | P+j } = #{ j in [1,E] : P == -j (mod D)}.
Cost O(Emax * roots-per-j). For quadratic P:  P(x)==-j  <=>  (2ax+b)^2 == b^2-4a(c+j) (mod D).

CLAIM 2 (constant offset E, symmetric band). D=l^k, l==3 (mod 4) prime. With
    2(b^2-4ac) == 4a(E+1)  (mod D)   =>   delta_{E+1-j} == -delta_j  (mod D),
and since -1 is a QNR mod l, each unit pair {delta_j, -delta_j} has exactly one QR -> exactly
2 roots total, INDEPENDENT of which. So the band count is O(k) (valuation classes), not O(E).

HALT QUESTION. The cavity is the region between TWO DIFFERENT envelopes bracketing the
non-polynomial hyperbola N/x; its offset E(x) = N u^{d+1}/L is VARIABLE and curved, with
E_max ~ D^{5/6}..D >> sqrt(D). So Claim 1 on the cavity costs O(E_max) > sqrt(D) (worse than
the affine method), and Claim 2's constant-E symmetric band is NOT the cavity -- its polylog
speed comes exactly from the class-number content CANCELLING, which is the content the cavity
count needs. We verify all of this.
"""
from math import isqrt, gcd, log
import random


def floor_div(a, b):
    return a // b


# ---------------------------------------------------------------- Claim 1
def claim1_direct(Pcoeffs, Efun, D, n):
    def P(x):
        return sum(c * x ** k for k, c in enumerate(Pcoeffs))
    return sum((P(x) + Efun(x)) // D - P(x) // D for x in range(n))


def claim1_identity(Pcoeffs, Efun, D, n):
    def P(x):
        return sum(c * x ** k for k, c in enumerate(Pcoeffs))
    Es = [Efun(x) for x in range(n)]
    Emax = max(Es) if Es else 0
    total = 0
    for j in range(1, Emax + 1):
        total += sum(1 for x in range(n) if P(x) % D == (-j) % D and Es[x] >= j)
    return total


def verify_claim1(trials=500, seed=1):
    rng = random.Random(seed)
    ok = 0
    for _ in range(trials):
        deg = rng.randrange(1, 4)
        P = [rng.randrange(-20, 20) for _ in range(deg + 1)]
        D = rng.randrange(2, 80)
        n = rng.randrange(0, 60)
        Evals = [rng.randrange(0, D) for _ in range(max(1, n))]
        Efun = lambda x: Evals[x]
        if claim1_direct(P, Efun, D, n) != claim1_identity(P, Efun, D, n):
            return {"status": "CLAIM1 MISMATCH", "case": (P, D, n)}
        ok += 1
    return {"status": "C == sum_j #{x: P(x)==-j (mod D), E(x)>=j}", "verified": f"{ok}/{trials}"}


def verify_quad_congruence(trials=600, seed=2):
    """P(x)==-j (mod D)  <=>  (2ax+b)^2 == b^2-4a(c+j) (mod D), for gcd(2a,D)=1."""
    rng = random.Random(seed)
    ok = 0
    for _ in range(trials):
        D = rng.randrange(3, 200)
        a = rng.randrange(1, D)
        if gcd(2 * a, D) != 1:
            continue
        b = rng.randrange(0, D); c = rng.randrange(0, D); j = rng.randrange(1, D)
        S1 = {x for x in range(D) if (a * x * x + b * x + c) % D == (-j) % D}
        rhs = (b * b - 4 * a * (c + j)) % D
        S2 = {x for x in range(D) if (2 * a * x + b) % D * ((2 * a * x + b) % D) % D == rhs}
        if S1 == S2:
            ok += 1
        else:
            return {"status": "CONGRUENCE MISMATCH", "case": (a, b, c, D, j)}
    return {"status": "(2ax+b)^2 == b^2-4a(c+j) (mod D) matches P(x)==-j", "verified_ok": ok}


# ---------------------------------------------------------------- Claim 2
def num_sqrt_roots(delta, l, k):
    """# of y in [0, l^k) with y^2 == delta (mod l^k), by brute (small modulus)."""
    D = l ** k
    d = delta % D
    return sum(1 for y in range(D) if (y * y) % D == d)


def verify_claim2(seed=3):
    rng = random.Random(seed)
    results = []
    sym_ok = pair_ok = band_ok = 0
    trials = 0
    for _ in range(400):
        l = rng.choice([3, 7, 11])                      # l == 3 (mod 4); keep D small for brute roots
        k = rng.randrange(1, 3)                          # k in {1,2} -> D <= 121
        D = l ** k
        a = rng.randrange(1, D)
        if gcd(a, l) != 1:
            continue
        b = rng.randrange(0, D); c = rng.randrange(0, D)
        inv4a = pow((4 * a) % D, -1, D)
        Ep1 = (2 * (b * b - 4 * a * c) * inv4a) % D       # E+1 from the symmetry condition
        E = (Ep1 - 1) % D
        if E < 2:
            continue
        trials += 1
        delta = lambda j: (b * b - 4 * a * (c + j)) % D
        # (a) symmetry delta_{E+1-j} == -delta_j
        if all(delta((E + 1 - j) % D) == (-delta(j)) % D for j in range(1, E + 1)):
            sym_ok += 1
        # (b) each UNIT pair contributes exactly 2 roots total (one QR, one QNR, mod l)
        pair_good = True
        for j in range(1, E + 1):
            jj = E + 1 - j
            if j >= jj:
                break
            dj, djj = delta(j), delta(jj)
            if dj % l != 0 and djj % l != 0:              # both units mod l
                if num_sqrt_roots(dj, l, k) + num_sqrt_roots(djj, l, k) != 2:
                    pair_good = False; break
        if pair_good:
            pair_ok += 1
        # (c) full band count: brute Σ_j #roots == paired/valuation accounting
        brute_band = sum(num_sqrt_roots(delta(j), l, k) for j in range(1, E + 1))
        # paired accounting: 2 per unit-pair + singular (v_l>0) handled directly
        paired = 0
        seen = set()
        for j in range(1, E + 1):
            jj = E + 1 - j
            if j in seen or jj in seen:
                continue
            seen.add(j); seen.add(jj)
            dj = delta(j)
            if j == jj:
                paired += num_sqrt_roots(dj, l, k)
            elif dj % l != 0 and delta(jj) % l != 0:
                paired += 2                                # unit pair: always exactly 2
            else:
                paired += num_sqrt_roots(dj, l, k) + num_sqrt_roots(delta(jj), l, k)  # singular: O(k) of them
        if paired == brute_band:
            band_ok += 1
    return {"trials": trials,
            "symmetry delta_{E+1-j}==-delta_j": f"{sym_ok}/{trials}",
            "unit_pair_contributes_exactly_2_roots": f"{pair_ok}/{trials}",
            "paired_count == brute_band_count": f"{band_ok}/{trials}",
            "note": "the unit pairs cancel to a CONSTANT 2 roots each with NO QR computation -- that is the O(k) "
                    "(not O(E)) speed; only the O(k) singular (v_l>0) offsets need direct handling."}


# ---------------------------------------------------------------- Cavity applicability
def cavity_offset_analysis(seed=5):
    """E(u)=N u^{d+1}/L for the real cavity: variable, and E_max ~ D^{5/6} >> sqrt(D)."""
    rng = random.Random(seed)
    def npr(x):
        x |= 1
        while pow(2, x - 1, x) != 1 or any(x % p == 0 for p in (3, 5, 7, 11, 13)):
            x += 2
        return x
    rows = []
    for pb in (16, 24, 32):
        p = npr(rng.randrange(1 << (pb - 1), 1 << pb)); q = npr(rng.randrange(1 << (pb - 1), 1 << pb))
        N = p * q; L = isqrt(N) - rng.randrange(5, 50)
        for d in (2, 4):
            D = L ** (d + 1)
            # constant-volume window Delta ~ N^{d/(2(d+2))}
            Delta = int(round(N ** (d / (2 * (d + 2)))))
            Emax = N * Delta ** (d + 1) // L
            # sample the gap at a few u to show it is variable/curved
            samples = [N * u ** (d + 1) // L for u in (1, Delta // 4 or 1, Delta // 2 or 1, Delta)]
            rows.append({"N_bits": N.bit_length(), "d": d, "D_bits": D.bit_length(),
                         "sqrtD_bits": D.bit_length() // 2, "Emax_bits": Emax.bit_length(),
                         "Emax > sqrtD (claim1 worse than affine)": Emax.bit_length() > D.bit_length() // 2,
                         "gap_samples_bits(u=1,Δ/4,Δ/2,Δ)": [s.bit_length() for s in samples],
                         "gap_is_constant?": len(set(samples)) == 1})
    return rows


def main():
    import json
    out = {
        "claim1_identity_exact": verify_claim1(),
        "claim1_quadratic_congruence": verify_quad_congruence(),
        "claim2_symmetry_and_cancellation": verify_claim2(),
        "cavity_offset_is_variable_and_Emax_exceeds_sqrtD": cavity_offset_analysis(),
        "verdict": (
            "BOTH identities are CORRECT and genuinely clever -- they are real floor-sum algorithmics, and the "
            "user's C/GMP correctness counts are believable. Claim 1 is an exact reindexing (verified) turning the "
            "floor-sum difference into counting modular roots; cost O(E_max). Claim 2 is a beautiful exact O(k) (not "
            "O(E)) count of a CONSTANT-offset SYMMETRIC band when D=l^k, l==3 mod 4 and 2(b^2-4ac)==4a(E+1): the "
            "symmetry delta_{E+1-j}==-delta_j plus (-1 a QNR mod l) makes each unit pair contribute EXACTLY 2 roots "
            "with no QR test (verified: symmetry, the constant-2-per-pair, and paired==brute band counts all match). "
            "BUT NEITHER breaks the sqrt(D) barrier for FACTORING, and the HALT does NOT fire: (1) the cavity's "
            "offset E(x)=N u^{d+1}/L is VARIABLE and curved (gap samples grow across the window) with E_max ~ "
            "D^{5/6}..D >> sqrt(D) -- so Claim 1 on the cavity costs O(E_max) > sqrt(D), WORSE than the affine-stride "
            "method. (2) Claim 2 requires a CONSTANT offset E tied to the coefficients by the symmetry; it counts a "
            "self-parallel band (the curve P/D and its vertical shift), NOT the cavity between two different envelopes "
            "bracketing the hyperbola. The hyperbola N/x is not polynomial, so no constant-offset polynomial band "
            "tracks it across a wide window -- bracketing forces a variable gap, which is exactly where the O(k) "
            "cancellation stops applying. (3) Crucially, Claim 2 is polylog PRECISELY because the symmetric band's "
            "quadratic-residue content CANCELS (the -1-QNR pairing removes it without ever computing it) -- and that "
            "residue/class-number content is exactly what the cavity count needs and cannot shed. So Claim 2 computes "
            "an easy quantity consistent with, not contradicting, the class-number barrier. Net: a real new "
            "floor-sum tool for constant-offset symmetric bands, but no sub-sqrt(D) counter for the factoring cavity; "
            "no sub-N^{1/4} path opens. If a VARIABLE-offset band that both brackets the hyperbola AND admits the "
            "-1-pairing cancellation is ever found, THAT is the HALT -- it is not present here."),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
