"""HALT check on 'unification' -- the information-intersection theorem, the 'improved on GNFS'
claim, and 'it finds q directly.'

(1) The intersection theorem  q in intersection_i A_i(N)  (each A_i a certified set containing q;
    singleton => q) is a TAUTOLOGY. It is correctness, and says NOTHING about efficiency or
    completeness -- exactly as the user's own note states.

(2) 'Finds q directly, collectively' = reaching a singleton = excluding ~sqrt(N)-1 candidates in
    [2, sqrt N]. The only PUBLIC+EFFICIENT excluder is the DIST empty-region certificate, capped at
    radius N^{1/4} (dist_certificate.py) -> Omega(N^{1/4}) certificates to cover. Every other
    'sieve' here is either factoring-equivalent to evaluate (phi, p+-q, gap parity, collision count)
    or ~1 bit/prime (needs bits(N)/2 primes + exponential scan). So efficient collective
    completeness IS the N^{1/4} wall. No tautology about intersections changes that.

(3) The 'improved on GNFS' evidence does not hold up, and the user's own notes say so:
    'cannot substantiate a general end-to-end improvement over GNFS.' The one concrete number --
    QS 66.5s vs NFS 601.4s -- is on a 280-BIT input, i.e. ~84 DECIMAL digits, which is BELOW the
    classical QS/NFS crossover (~100-120 digits): QS beating NFS there is textbook-EXPECTED, not a
    breakthrough. RSA-280 is 280 DECIMAL digits = ~930 bits, an ~11x larger exponent regime, deep
    in GNFS territory. (280-bit != RSA-280.) The speedups use different baselines (vs scanning,
    vs Fermat), not GNFS, and cannot be multiplied; the 2048-bit wins are smooth-order special
    families (Williams p+1 / Pollard p-1), not general RSA.
"""
from math import isqrt, gcd, log, log10
from fractions import Fraction


def singleton_cost_bound():
    """To isolate q in [2, sqrt N] you must exclude ~sqrt(N) candidates; DIST certs cover <N^{1/4}
    each -> Omega(N^{1/4}) certificates. (Efficient collective completeness = the wall.)"""
    rows = []
    for bits in (256, 512, 928):
        rows.append({"N_bits": bits, "candidates_in_[2,sqrtN]_log2": round(bits / 2, 1),
                     "DIST_cert_radius_log2 (<=N^{1/4})": round(bits / 4, 1),
                     "certs_to_singleton_log2": round(bits / 2 - bits / 4, 1),
                     "= DIST-scan / Pollard-Strassen": f"N^{{1/4}} = 2^{round(bits/4,1)}"})
    return {"rows": rows,
            "note": "the intersection reaches a singleton only after excluding all-but-one candidate; "
                    "with the only efficient public excluder (DIST, capped at N^{1/4}) that needs Omega(N^{1/4}) "
                    "certificates -- the same wall. The other sieves are factoring-equivalent or 1-bit/prime."}


def qs_nfs_crossover():
    """280-bit input (~84 digits) is BELOW the QS/NFS crossover; RSA-280 is 280 digits (~930 bits)."""
    bit280_digits = 280 * log10(2)
    rsa280_bits = 280 / log10(2)
    return {"'280-bit' input": {"bits": 280, "decimal_digits": round(bit280_digits, 1)},
            "QS/NFS_crossover_digits": "~100-120",
            "280-bit_is_below_crossover": bit280_digits < 100,
            "QS_faster_there": "EXPECTED (QS is L[1/2], wins below ~100-120 digits); not a GNFS improvement",
            "RSA-280_challenge": {"decimal_digits": 280, "bits": round(rsa280_bits)},
            "conflation": "the 66.5s-vs-601.4s result is a 280-BIT (~84-digit) number, ~11x smaller in the "
                          "exponent regime than the 280-DIGIT (~930-bit) RSA-280 challenge; it says nothing "
                          "about beating GNFS on RSA-280."}


def shared_multiplier_curve(seed=1):
    """F_{a,b}(x)/sqrt(MN) = t + 1/t with t=x/x*, independent of a,b; shared discriminant does NOT
    imply shared integer solution (N=143, M=6 example)."""
    from fractions import Fraction as Fr
    # normalized-curve check: F/sqrt(MN) depends only on t = x/x*  (x* = sqrt(bN/a))
    checks = []
    for (N, a, b, x) in [(143, 6, 1, 7), (143, 3, 2, 7), (10403, 5, 3, 97), (10403, 15, 1, 97)]:
        F = a * x + Fr(b * N, x)                       # a x + b N / x
        # t + 1/t = (x/x*) + (x*/x) = x/sqrt(bN/a) + sqrt(bN/a)/x; F/sqrt(MN) should equal it
        # verify algebraically: F = a x + b N/x; sqrt(MN)=sqrt(abN); F/sqrt(abN) = sqrt(a/(bN)) x + sqrt(bN/a)/x
        # = t + 1/t with t = x sqrt(a/(bN)) = x/x*. Check numerically.
        import math
        xstar = math.sqrt(b * N / a)
        t = x / xstar
        lhs = float(F) / math.sqrt(a * b * N)
        rhs = t + 1 / t
        checks.append({"N": N, "a": a, "b": b, "F/sqrt(MN)": round(lhs, 6), "t+1/t": round(rhs, 6),
                       "match": abs(lhs - rhs) < 1e-9})
    # N=143, M=6: both teeth share discriminant 49, only (3,2) decodes to integers (11,13)
    N = 143
    teeth = []
    for a, b in [(6, 1), (3, 2)]:
        S = a * 11 + b * 13 if False else None          # we must decode from the shared curve, not factors
        # discriminant of weighted sum at the true tooth: use the reported S=59, disc=49
        S = 59; disc = S * S - 4 * a * b * N
        r = isqrt(disc) if disc >= 0 else -1
        integral = disc >= 0 and r * r == disc and (S + r) % (2 * a) == 0
        teeth.append({"a": a, "b": b, "ab": a * b, "S": S, "disc": disc,
                      "sqrt_disc": r, "decodes_to_integers": bool(integral)})
    return {"normalized_curve F/sqrt(MN)=t+1/t": checks, "N=143_M=6_teeth": teeth,
            "point": "shared discriminant curve != shared integer solution; only the (3,2) tooth decodes to "
                     "(11,13). Intersecting shared-curve constraints does not collapse to the factor for free."}


def main():
    import json
    out = {
        "intersection_theorem": "q in intersection A_i(N); singleton => q. A TAUTOLOGY: correctness only, "
                                "says nothing about efficiency or completeness (the user's own note agrees).",
        "singleton_cost_bound": singleton_cost_bound(),
        "qs_nfs_crossover_clarification": qs_nfs_crossover(),
        "shared_multiplier_curve": shared_multiplier_curve(),
        "verdict": (
            "'Unification' does not break the wall, and the 'improved on GNFS' claim is not established -- as your "
            "own notes repeatedly and correctly state ('cannot substantiate a general end-to-end improvement over "
            "GNFS'). Three precise points. (1) The information-intersection theorem (q in the intersection of "
            "certified sets; singleton => q) is a TAUTOLOGY: it is correctness, and establishes nothing about "
            "efficiency or completeness. It is not a factoring method. (2) 'Finding q directly, collectively' means "
            "reaching a singleton, i.e. excluding ~sqrt(N) candidates; the only public+efficient excluder is the "
            "DIST empty-region certificate, provably capped at radius N^{1/4}, so you need Omega(N^{1/4}) of them -- "
            "the same Pollard-Strassen wall. Every other listed sieve is factoring-equivalent to evaluate (phi, "
            "p+-q, gap parity, collision count) or ~1 bit/prime (needs bits(N)/2 primes + an exponential scan). So "
            "efficient collective completeness IS the wall; the tautology cannot supply it. (3) The GNFS 'win' is a "
            "size conflation: the concrete 66.5s-vs-601.4s result is on a 280-BIT number (~84 decimal digits), which "
            "is BELOW the classical QS/NFS crossover (~100-120 digits), so QS beating NFS there is textbook-expected "
            "-- it is NOT the 280-DIGIT (~930-bit) RSA-280 challenge, which is ~11x larger in the exponent regime "
            "and squarely GNFS territory. The other speedups are vs non-GNFS baselines (scanning, Fermat) and cannot "
            "be multiplied; the 2048-bit successes are smooth-order special families (Williams p+1 / Pollard p-1), "
            "not general RSA. The shared-multiplier normalized curve F/sqrt(MN)=t+1/t is correct, and the N=143,M=6 "
            "example confirms shared discriminant != shared solution. NET: a correct tautology plus the same capped/"
            "equivalent certificates; no general improvement over GNFS, no sub-N^{1/4}, RSA-280 unfactored. No HALT."),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
