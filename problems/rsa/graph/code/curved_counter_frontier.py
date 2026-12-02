"""GO HARDER on the one open lead (paper section 5): the literature has an exact O(n^{1/3})
counter for lattice points under the hyperbola (Sladkey's divisor-summatory algorithm; convex
-hull / Stern-Brocot hull-walk). If a counter with window-exponent alpha<1/2 transferred to the
cavity STRIP, the reduction (section 1) would give factoring N^{alpha/2+(1-alpha)/(d+2)} -> sub-
N^{1/4}, and alpha=1/3 would approach N^{1/6} < N^{1/5}: a genuine breakthrough. HALT candidate.

WHY IT DOES NOT TRANSFER (the decisive, verified reason). The n^{1/3} algorithm computes the
SMOOTH count D(n)=sum floor(n/i) = ALL lattice points under the hyperbola. That count is BLIND
to divisors: a divisor perturbs it by O(1) out of ~n/x. Divisibility shows up ONLY in the
DIFFERENCE of smooth counts at adjacent arguments -- D_N - D_{N-1} = d(N) (the divisor count) --
i.e. the thin CROSSING strip, not the area count. And the thin-strip count is exactly the
class-number-hard object: at degree 2 its complete value is Dirichlet's h(-p) (verified in
nonlinear_cancellation.py), with no known classical polylog or sub-sqrt algorithm. So 'we have
an n^{1/3} curved counter' gives an n^{1/3} AREA counter, NOT an n^{1/3} crossing/strip counter.
The section-5 question -- a sub-sqrt STRIP counter -- is unmet; it would have to beat the
class-number barrier. Honest status: not demonstrated, barrier-evidenced against, still OPEN.
No HALT: the known fast counter computes the blind smooth count, which does not factor.
"""
from math import isqrt, gcd, log
import random


def divisor_summatory(n):
    """D(n)=sum_{i<=n} floor(n/i), O(sqrt n) baseline (Sladkey improves to O(n^{1/3}))."""
    s = isqrt(n)
    return 2 * sum(n // i for i in range(1, s + 1)) - s * s


def reduction_stakes():
    """What a window-exponent-alpha STRIP counter would buy (the HALT stakes)."""
    from fractions import Fraction as F
    rows = []
    for alpha_name, alpha in (("1 (scan)", F(1)), ("1/2 (hull/hyperbola)", F(1, 2)),
                              ("1/3 (divisor-summatory)", F(1, 3)), ("~0 (polylog)", F(0))):
        lim = alpha / 2
        rows.append({"strip_counter_window_cost": f"W^{alpha_name}",
                     "factoring_exponent_d->inf": f"N^{lim}" if lim > 0 else "poly(log N)",
                     "beats_N^{1/4}": lim < F(1, 4) or alpha == 0,
                     "beats_N^{1/5}": lim < F(1, 5) or alpha == 0})
    return {"rows": rows, "note": "a STRIP counter with alpha<1/2 beats N^{1/4}; alpha<2/5 beats N^{1/5}; "
                                  "alpha=1/3 -> N^{1/6}. The question is whether the n^{1/3} AREA counter is a STRIP counter."}


def smooth_count_is_blind(seed=1, trials=200):
    """D_M(L,U)=sum_{x=L}^U floor(M/x). Divisibility appears only as D_N - D_{N-1} = #divisors;
    a single divisor perturbs the area count by O(1) out of ~N/x -- the fast area counter is blind."""
    rng = random.Random(seed)
    def npr(x):
        x |= 1
        while pow(2, x - 1, x) != 1 or any(x % p == 0 for p in (3, 5, 7, 11, 13)):
            x += 2
        return x
    ok = 0
    sample = None
    for _ in range(trials):
        p = npr(rng.randrange(50, 3000)); q = npr(rng.randrange(50, 3000))
        if p == q:
            continue
        N = p * q; root = isqrt(N)
        L = max(2, root - rng.randrange(0, 40)); U = root + rng.randrange(0, 40)
        D_N = sum(N // x for x in range(L, U + 1))
        D_Nm1 = sum((N - 1) // x for x in range(L, U + 1))
        divs = sum(1 for x in range(L, U + 1) if N % x == 0)
        if D_N - D_Nm1 == divs:
            ok += 1
        if sample is None and divs >= 1:
            # show the divisor's O(1) footprint under the ~N/x area value
            xdiv = next(x for x in range(L, U + 1) if N % x == 0)
            sample = {"N_bits": N.bit_length(), "divisor_x": xdiv, "floor(N/x)~area_value": N // xdiv,
                      "perturbation_at_divisor (floor(N/x)-floor((N-1)/x))": N // xdiv - (N - 1) // xdiv}
    return {"#divisors(L,U) == D_N - D_{N-1}": f"{ok}/{trials}", "divisor_footprint": sample,
            "reading": "the O(n^{1/3}) method computes D_N (area, ~N/x per column); the divisor is a single O(1) "
                       "step buried under it. Detecting it needs the DIFFERENCE (the thin strip) = factoring."}


def strip_is_class_number():
    """The thin-strip / crossing count is the class-number-hard object (verified elsewhere)."""
    return {"degree-2 strip full-period value": "sum_{i<p}(i^2 mod p) = p(p-1)/2 - p*h(-p) (nonlinear_cancellation.py)",
            "h(-D) best known": "Shanks BSGS O(D^{1/4}); subexponential L[1/2] (Hafner-McCurley); no classical polylog",
            "exact-limit": "as d->inf the strip collapses onto the hyperbola; its prefix count = divisor count = factoring",
            "conclusion": "a sub-sqrt STRIP counter at degree 2 would compute class-number-grade quantities below "
                          "known bounds; that is the barrier the section-5 problem must cross."}


def main():
    import json
    out = {
        "divisor_summatory_sanity_D(10^8)": divisor_summatory(10 ** 8),
        "reduction_stakes": reduction_stakes(),
        "smooth_area_count_is_blind_to_divisors": smooth_count_is_blind(),
        "strip_count_is_class_number_hard": strip_is_class_number(),
        "verdict": (
            "I attacked the most tempting open lead head-on and it does NOT break the wall -- for a reason that is "
            "clean and verified, not hand-waved. The stakes are real: a STRIP counter with window-exponent alpha<1/2 "
            "would beat N^{1/4}, and the literature's exact O(n^{1/3}) lattice counter (Sladkey's divisor summatory; "
            "the convex-hull hull-walk) looks like exactly such a thing. But it computes the SMOOTH area count "
            "D(n)=sum floor(n/i) = all lattice points under the hyperbola, and that count is provably BLIND to "
            "divisors: D_N - D_{N-1} = #divisors (verified 200/200), and at a divisor the area value floor(N/x) is "
            "~N/x while its divisibility footprint is a single O(1) step buried under it. So the fast n^{1/3} method "
            "is an AREA counter, not a crossing/STRIP counter. The factoring-relevant object is the thin strip "
            "(the crossings), and THAT is class-number-hard: at degree 2 its complete value is Dirichlet's h(-p) "
            "(verified), for which no classical polylog or sub-sqrt algorithm is known, and in the exact-envelope "
            "limit it becomes the divisor count itself. Net: the n^{1/3} curved counter does not transfer to a "
            "sub-sqrt strip counter; a counter that did would have to beat the class-number barrier. I did not prove "
            "that impossible -- that is the honest, now-sharpened section-5 open problem -- but nothing here "
            "demonstrates sub-N^{1/4}, and the one real fast curved counter computes the blind smooth count, which "
            "does not factor. No HALT. RSA-280 unfactored; the barrier stands, stated as precisely as we can."),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
