"""A unified theory of the factoring searches: three collision targets, one
extractor, and two cost laws.

Every factoring method in this repository -- sawtooth / Fermat, the N^{1/4} box,
Pollard rho and p-1, SQUFOF, order-finding (Harvey N^{1/5}), Schnorr-Lenstra in
the imaginary class group, and QS/GNFS -- is an instance of ONE skeleton:

    search a structured set S for a COLLISION witnessing a nontrivial element of
    a 2-torsion / kernel, then recover a factor by a single gcd.

The methods differ in (i) WHICH target they hit and (ii) HOW the search cost
scales.  This module makes both axes explicit, as equations, and VERIFIES them.

== Axis 1: the collision target (all three end in gcd) ==

  (T1) sqrt-of-unity   x^2 == y^2 (mod N), x != +-y   ->  gcd(x-y, N)
         [Fermat, sawtooth, CFRAC, QS, GNFS]   -- 2-torsion of (Z/NZ)^*
  (T2) ambiguous form  reduced (a,b,c) of disc -4N with f == f^{-1}  -> gcd
         [SQUFOF (real), Schnorr-Lenstra (imaginary)] -- 2-torsion of the class group
  (T3) kernel element  alpha^k == alpha^j (mod p) but not (mod N)  -> gcd(alpha^{k-j}-1, N)
         [rho, Pollard p-1, Williams p+1, order-finding/Harvey] -- kernel of a mult. map

== Axis 2: the two cost laws (both are 'collect + combine' minimised) ==

  (C1) COLLISION / geometric law.  Search space |S| = N^sigma; a group structure
       lets baby/giant steps (product tree) find the collision in
            cost(s) = s + |S|/s   ->  min at s = sqrt|S|  ->  N^{sigma/2}.
       So the deterministic exponent is EXACTLY half the space exponent:
            box        sigma = 1/2 (interval [1,sqrt N])      -> 1/4
            SQUFOF     sigma = 1/2                             -> 1/4
            rho        sigma = 1/2 (birthday on [1,sqrt N])    -> 1/4
            Harvey     sigma = 2/5 (Lehman-reduced)            -> 1/5
       The ONLY way down is to shrink sigma.

  (C2) SMOOTHNESS / sub-exponential law.  No group structure: collect relations
       that are B-smooth, combine by linear algebra.  With the Dickman density
       rho(u), u = ln X / ln B (X = size of the integers tested),
            cost(B) = (#relations)/Prob(smooth) + (linear algebra)
                    ~ B / rho(u) + B^2    ->  min  ->  L_N[1/2, 1].
       GNFS lowers X from ~sqrt N to number-field NORMS of size ~exp(L): the SAME
       optimisation, now also over the degree d, lands at L_N[1/3, (64/9)^{1/3}].

== The equivalence classes ==

  [FACT]  factoring-equivalent oracles (each gives the other in rand-poly time):
          exact hilo comparator, sigma(N), phi(N), p+q, h(-4N), ord of a random
          unit, one abundance bit, sqrt(-1) mod N.  (Bach-Miller-Shallit 1986 ff.)
  [SQRT]  localizable geometric search: {box, SQUFOF, rho} ~ N^{1/4};
          Harvey N^{1/5} is in C1 but is a GLOBAL sweep, not a per-turn comparator.
  [SUBEXP] smoothness search: QS, Schnorr-Lenstra ~ L[1/2]; GNFS ~ L[1/3].

== Can we beat L[1/2] / L[1/3]? ==  (honest; see UNIFIED-SEARCH.md / the paper)
  - L[1/2] is already beaten -- by GNFS (smaller norms).  The lever is norm size.
  - Beating L[1/3] needs norms smaller than GNFS-optimal for the same coverage;
    conjectured impossible (tower/multiple NFS improve only the CONSTANT).
  - Beating N^{1/4} per-turn (a faster exact hilo) needs a LOCALIZABLE sigma<1/2:
    an N-only filter psi_N on the half-sum with vanishing density.  By [FACT] such
    a filter would be a factoring breakthrough; the repo's window_rank_experiment
    measured its density and found it does NOT vanish (quantified null).

Verified in __main__: the three extractors, and the C1 exponent law = sigma/2.
"""
import math
import os
import sys
from math import gcd, isqrt, log

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


# ---------------------------------------------------------------------------
# One extractor.  Each collision target reduces to this gcd.
# ---------------------------------------------------------------------------

def extract_sqrt_of_unity(N, x, y):
    """T1: from x^2 == y^2 (mod N) with x != +-y, return a factor (or None)."""
    if (x * x - y * y) % N != 0:
        return None
    if x % N in (y % N, (-y) % N):
        return None
    g = gcd((x - y) % N, N)
    return g if 1 < g < N else None


def extract_kernel(N, base_pow_k, base_pow_j):
    """T3: from alpha^k == alpha^j (mod p) but not (mod N), return gcd-1 factor."""
    g = gcd((base_pow_k - base_pow_j) % N, N)
    return g if 1 < g < N else None


# ambiguous-form extractor (T2) lives in imaginary_class_group.factor_from_ambiguous


# ---------------------------------------------------------------------------
# Axis-2 cost laws, as functions (predicted exponents, derived not measured).
# ---------------------------------------------------------------------------

def c1_exponent(space_exponent_sigma):
    """Geometric law: deterministic exponent = sigma/2 (collision class)."""
    return space_exponent_sigma / 2.0


_DICK_STEPS = 2000
_DICK_TABLE = None       # vals[k] = rho(k*h); I[k] = cumulative integral to k*h


def _build_dickman(umax=12.0, steps=_DICK_STEPS):
    """Tabulate rho on a uniform grid (h=1/steps) via u*rho(u)=int_{u-1}^u rho."""
    h = 1.0 / steps
    n = int(umax * steps) + 2
    vals = [0.0] * n
    I = [0.0] * n                               # I[k] = int_0^{k h} rho
    for k in range(n):
        x = k * h
        if x <= 1.0:
            vals[k] = 1.0
        else:
            # int_{x-1}^{x} rho = I(x) - I(x-1); I(x) ~ I[k-1] + trap(vals[k-1], rho(x))
            # rho(x) = (I(x) - I(x-1))/x, and I(x)=I[k-1]+0.5 h(vals[k-1]+rho(x)) -> solve
            km1 = k - steps                      # index of x-1 (exact: steps per unit)
            Ixm1 = I[km1] if km1 >= 0 else 0.0
            # rho(x) = ( I[k-1] + 0.5 h vals[k-1] - Ixm1 + 0.5 h rho(x) ) / x
            num = I[k - 1] + 0.5 * h * vals[k - 1] - Ixm1
            vals[k] = num / (x - 0.5 * h)
        if k:
            I[k] = I[k - 1] + 0.5 * h * (vals[k - 1] + vals[k])
    return vals, h, n


def dickman_rho(u):
    """Dickman rho(u): density of u-smooth numbers (tabulated, O(1) lookup)."""
    global _DICK_TABLE
    if u <= 0:
        return 0.0
    if u <= 1:
        return 1.0
    if _DICK_TABLE is None:
        _DICK_TABLE = _build_dickman()
    vals, h, n = _DICK_TABLE
    k = int(round(u / h))
    if k >= n:
        return vals[-1]
    return vals[k]


def qs_cost_log(N, B):
    """log of QS-style cost(B) = B/rho(u) + B^2, u = ln(sqrt N)/ln B  (C2)."""
    lnB = log(B)
    u = (0.5 * log(N)) / lnB
    collect = B / max(dickman_rho(u), 1e-300)
    linalg = B * B
    return log(collect + linalg)


def L(N, a, c):
    """L_N[a, c] = exp(c * (ln N)^a * (ln ln N)^{1-a})."""
    lnN = log(N)
    return math.exp(c * (lnN ** a) * (log(lnN) ** (1 - a)))


def optimal_qs(N):
    """Minimise qs_cost_log(N,B) over B; return (B*, log cost*, L[1/2,1] log)."""
    best = None
    B = 10.0
    while B < 10 ** 13:
        lc = qs_cost_log(N, B)
        if best is None or lc < best[1]:
            best = (B, lc)
        B *= 1.15
    return best[0], best[1], log(L(N, 0.5, 1.0))


# ---------------------------------------------------------------------------
# Instances (toy factoring, to confirm the targets + the C1 law empirically).
# ---------------------------------------------------------------------------

def _fit_slope(points):
    xs = [math.log(x) for x, _ in points]
    ys = [math.log(y) for _, y in points]
    n = len(xs)
    sx, sy = sum(xs), sum(ys)
    sxx = sum(a * a for a in xs)
    sxy = sum(a * b for a, b in zip(xs, ys))
    return (n * sxy - sx * sy) / (n * sxx - sx * sx)


if __name__ == "__main__":
    import json
    from random import Random
    from cfrac import _is_prime

    rng = Random(7)
    report = {}

    def rp(bits):
        while True:
            n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if _is_prime(n):
                return n

    # (A) the three collision targets each extract a factor -----------------
    targets = {}
    # T1 sqrt-of-unity, straight from Fermat half-sum a^2 - N = b^2:
    p, q = rp(20), rp(20)
    N = p * q
    a = (p + q) // 2
    b = (p - q) // 2
    targets["T1_sqrt_of_unity"] = extract_sqrt_of_unity(N, a, b) in (p, q)
    # T2 ambiguous form (imaginary class group, Schnorr-Lenstra):
    import imaginary_class_group as icg
    f, _ = icg.schnorr_lenstra(N, B=1500, tries=60, seed=1)
    targets["T2_ambiguous_form"] = f in (p, q)
    # T3 kernel element (collision alpha^k==alpha^j mod one prime only):
    #   build alpha with alpha^(p-1)==1 mod p -> gcd(alpha^(p-1)-1, N) hits p.
    alpha = 2
    targets["T3_kernel_element"] = extract_kernel(N, pow(alpha, p - 1, N), 1) in (p, q)
    report["collision_targets"] = targets
    report["collision_targets_ok"] = all(targets.values())

    # (B) the C1 geometric law: deterministic exponent == sigma/2 ------------
    from nd_sawtooth_box import struct_cost
    from order_finding_factor import factor_semiprime as of_factor
    from squfof import squfof

    law = {}

    # box: sigma = 1/2 (interval [1,sqrt N]); struct cost s + T/s at d=2
    pts = [(1 << bbits, struct_cost(1 << bbits, 2)) for bbits in (256, 384, 512, 768, 1024)]
    law["box"] = {"sigma": 0.5, "predicted_sigma_over_2": 0.25,
                  "measured_slope": round(_fit_slope(pts), 3)}

    # order-finding: sigma = 2/5 (Lehman-reduced); candidate work s+m
    pts = []
    for tb in (16, 20, 24, 28, 32, 36):
        half = tb // 2
        pr = [n for n in range(1 << (half - 1), 1 << half)
              if _is_prime(n)]
        sam = []
        for _ in range(5):
            pp, qq = rng.sample(pr, 2)
            st = {}
            of_factor(pp * qq, stats=st)
            if "s" in st:
                sam.append(st["s"] + st["m"])
        if sam:
            pts.append((1 << tb, sum(sam) / len(sam)))
    law["order_finding"] = {"sigma": 0.4, "predicted_sigma_over_2": 0.2,
                            "measured_slope": round(_fit_slope(pts), 3)}

    # SQUFOF: sigma = 1/2; forward_steps ~ N^{1/4}
    pts = []
    for tb in (30, 36, 42, 48, 54, 60):
        half = tb // 2
        steps = []
        for _ in range(6):
            pp, qq = rp(half), rp(half)
            while qq == pp:
                qq = rp(half)
            g, st = squfof(pp * qq)
            if g and st.get("forward_steps"):
                steps.append(st["forward_steps"])
        if steps:
            pts.append((1 << tb, sum(steps) / len(steps)))
    law["squfof"] = {"sigma": 0.5, "predicted_sigma_over_2": 0.25,
                     "measured_slope": round(_fit_slope(pts), 3) if len(pts) >= 2 else None}

    report["c1_geometric_law"] = law
    report["c1_law_ok"] = (
        abs(law["box"]["measured_slope"] - 0.25) < 0.05
        and abs(law["order_finding"]["measured_slope"] - 0.2) < 0.08
        and law["squfof"]["measured_slope"] is not None
        and abs(law["squfof"]["measured_slope"] - 0.25) < 0.08
    )

    # (C) the C2 smoothness law: Dickman density (asymptotic) + the L[1/2] optimum
    def smooth_density(X, Bsm):
        cnt = 0
        for n in range(2, X):
            m, d, big = n, 2, 1
            while d * d <= m:
                while m % d == 0:
                    big = d
                    m //= d
                d += 1
            if m > 1:
                big = max(big, m)
            if big <= Bsm:
                cnt += 1
        return cnt / (X - 2)

    # (C.1) rho(u) is the X->infinity limit; at finite X the density OVERSHOOTS
    # and converges DOWN to rho(u) as X grows.  Demonstrate at fixed u=2.
    conv = []
    for X in (2000, 20000, 120000):
        Bsm = X ** 0.5                      # u = ln X / ln(sqrt X) = 2 exactly
        d = smooth_density(X, Bsm)
        conv.append({"X": X, "u": 2.0, "measured": round(d, 4),
                     "ratio_to_rho": round(d / dickman_rho(2.0), 3)})
    report["dickman_convergence_u2"] = {"rho(2)": round(dickman_rho(2.0), 4),
                                        "rows": conv}
    ratios = [r["ratio_to_rho"] for r in conv]
    report["dickman_converges_ok"] = ratios[0] > ratios[-1] > 1.0  # decreasing toward 1

    # (C.2) the QS optimum has the L[1/2,1] FORM: log_cost/log_L ~ constant in N
    qs_rows = []
    for bits in (128, 192, 256, 320, 384):
        Nb = 1 << bits
        Bstar, logc, logL = optimal_qs(Nb)
        qs_rows.append({"bits": bits, "log_cost": round(logc, 2),
                        "log_L[1/2,1]": round(logL, 2),
                        "ratio": round(logc / logL, 3)})
    rr = [r["ratio"] for r in qs_rows]
    mean_r = sum(rr) / len(rr)
    cv = (sum((x - mean_r) ** 2 for x in rr) / len(rr)) ** 0.5 / mean_r
    report["qs_optimum_vs_L"] = {"rows": qs_rows, "mean_ratio": round(mean_r, 3),
                                 "coeff_of_variation": round(cv, 4)}
    report["qs_has_L_half_form_ok"] = cv < 0.05   # constant ratio => L[1/2] form

    report["all_ok"] = bool(report["collision_targets_ok"] and report["c1_law_ok"]
                            and report["dickman_converges_ok"]
                            and report["qs_has_L_half_form_ok"])
    print(json.dumps(report, indent=1))
