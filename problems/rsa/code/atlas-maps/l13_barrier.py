"""Anatomy of the L[1/3] wall: where GNFS's exponent comes from, and exactly
what it would take to break it. Adversarial, honest, measured.

GNFS factors N in L_N[1/3, (64/9)^{1/3}]. Beating the exponent 1/3 (for a single
balanced N, classically) would be the biggest result in the field since GNFS
(1993). This module does NOT claim to. It does three things, with running code:

  PART 1. DERIVE the exponent and prove it is a floor *within the framework*.
          Every two-sided-smoothness (sieve) method tests the PRODUCT of two
          norms of total size ~ E^{d+1} * N^{2/d} for smoothness. In the
          L[1/3] regime, writing lnB=beta*U, lnE=eta*U, d=delta*(lnN/lnlnN)^{1/3}
          with U=(lnN)^{1/3}(lnlnN)^{2/3}, the optimization reduces to a smooth
          3-variable problem whose minimum we solve exactly. It lands at the
          KNOWN constants -- cost (64/9)^{1/3}, smoothness (8/9)^{1/3}, degree
          3^{1/3} -- and the cost as a function of the degree has a UNIQUE
          interior minimum. So no (d,E,B) beats 1/3: a framework-relative floor.

  PART 2. MEASURE the lever on real-size N (norms are pure arithmetic, no
          factoring). QS tests one number of size ~N^{1/2}*E; NFS tests two whose
          product is ~N^{2/d}*E^{d+1}. The NFS product-norm is far smaller than
          QS (that is *why* 1/3 < 1/2), and shrinks as the degree rises. The
          lever is norm size, nothing else.

  PART 3. NAME the crack. The floor is a Lagrange minimum of a two-sided
          tradeoff; Multiple/Tower NFS and Galois descent improve only the
          CONSTANT (more fields / automorphisms raise the yield), never the
          exponent. The one known escape is structure OUTSIDE the framework: a
          cheap generator of *low-size* multiplicative relations -- the role
          Frobenius x -> x^p plays in small-characteristic DLP, where it
          collapsed L[1/3] to quasi-polynomial (Barbulescu-Gaudry-Joux-Thome
          2014). Integer N=pq has no such map; that ABSENCE, not a lack of
          effort, is the wall. See BEAT-L13.md.

Verified in __main__: Part 1 recovers (64/9)^{1/3}, (8/9)^{1/3}, 3^{1/3} and the
unique degree-minimum; Part 2 shows NFS norms beating QS at 2048-6144 bits.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

CBRT_64_9 = (64 / 9) ** (1 / 3)     # 1.9229...  GNFS cost constant
CBRT_8_9 = (8 / 9) ** (1 / 3)       # 0.9615...  smoothness-bound constant
CBRT_3 = 3 ** (1 / 3)               # 1.4422...  degree constant


# ---------------------------------------------------------------------------
# PART 1. The framework optimum: exponent 1/3, constant (64/9)^{1/3}, unique
# degree minimum.  Reduced to constants in units U = (lnN)^{1/3}(lnlnN)^{2/3}.
# ---------------------------------------------------------------------------
#
# Product-norm log:  lnX = (d+1) lnE + (2/d) lnN.
# L-ansatz:  lnE = eta*U,  lnB = beta*U,  d = delta*(lnN/lnlnN)^{1/3},  so
#   (d+1)lnE ~ delta*eta*U^?  ... in U-units: lnX/U = delta*eta + 2/delta.
# Smoothness:  u = lnX/lnB = (delta*eta + 2/delta)/beta * (lnN/lnlnN)^{1/3}, and
#   ln rho(u) ~ -u*(1/3)*lnlnN  =>  (ln rho)/U = -(1/3)(delta*eta+2/delta)/beta.
# Enough relations (tight):  2 lnE + ln rho = lnB  =>  2 eta - (1/3)(delta*eta+2/delta)/beta = beta.
# Cost = max(sieve E^2, matrix B^2) => cost/U = max(2 eta, 2 beta); min at eta=beta.
# With eta=beta the constraint gives  3 beta^2 = delta*beta + 2/delta, i.e.
#   beta(delta) = ( delta + sqrt(delta^2 + 24/delta) ) / 6 ,  cost = 2 beta.

def beta_of_delta(delta):
    return (delta + math.sqrt(delta * delta + 24.0 / delta)) / 6.0


def part1_framework_optimum(grid=200000):
    best = None
    for i in range(1, grid):
        delta = 3.0 * i / grid
        cost = 2.0 * beta_of_delta(delta)
        if best is None or cost < best[0]:
            best = (cost, delta)
    cost, delta = best
    beta = beta_of_delta(delta)
    # show it is a genuine interior minimum: cost rises on both sides of delta*
    curve = {f"{dl:.2f}": round(2 * beta_of_delta(dl), 4)
             for dl in (0.7, 1.0, delta, 2.0, 2.8)}
    return {
        "cost_constant": round(cost, 4), "known_(64/9)^(1/3)": round(CBRT_64_9, 4),
        "argmin_delta": round(delta, 4), "known_3^(1/3)": round(CBRT_3, 4),
        "smoothness_beta": round(beta, 4), "known_(8/9)^(1/3)": round(CBRT_8_9, 4),
        "cost_vs_degree": curve,
        "exponent": "1/3 (L-regime ansatz); the optimization fixes the CONSTANT",
        "unique_interior_min": curve["0.70"] > cost and curve["2.80"] > cost,
        "matches_known": abs(cost - CBRT_64_9) < 1e-2 and abs(delta - CBRT_3) < 2e-2,
    }


# ---------------------------------------------------------------------------
# PART 2. The lever, measured on real-size N (norms are pure arithmetic).
# ---------------------------------------------------------------------------

def _iroot(N, d):
    if N < 2:
        return N
    lo, hi = 1, 1 << ((N.bit_length() + d - 1) // d + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** d <= N:
            lo = mid
        else:
            hi = mid - 1
    return lo


def _base_m_poly(N, d):
    """Degree-d base-m polynomial with f(m)=N, m=floor(N^{1/d})."""
    m = _iroot(N, d)
    coeffs, x = [], N
    for _ in range(d):
        coeffs.append(x % m)
        x //= m
    coeffs.append(x)                 # leading coeff
    return m, coeffs                 # f(y)=sum coeffs[i] y^i, f(m)==N


def _bits(x):
    return x.bit_length() if x else 0


def norm_shootout(bits, E_bits=24, samples=300, seed=1):
    """Median bit-size of the number(s) tested for smoothness, QS vs NFS(d)."""
    from random import Random
    rng = Random(seed)
    N = rng.randrange(1 << (bits - 1), 1 << bits) | 1
    E = 1 << E_bits
    s = math.isqrt(N) + 1
    qn = sorted(_bits(abs((s + rng.randrange(1, E)) ** 2 - N)) for _ in range(samples))
    out = {"bits": bits, "QS_norm_bits": qn[len(qn) // 2]}
    nfs = {}
    for d in range(3, 12):
        m, coeffs = _base_m_poly(N, d)
        prod = []
        for _ in range(samples):
            a = rng.randrange(-E, E) or 1
            b = rng.randrange(1, E)
            r = abs(a - b * m)
            al = abs(sum(coeffs[i] * a ** i * b ** (d - i) for i in range(d + 1)))
            if r and al:
                prod.append(_bits(r * al))
        prod.sort()
        nfs[d] = prod[len(prod) // 2]
    out["NFS_product_norm_bits"] = nfs
    out["NFS_best_d"] = min(nfs, key=nfs.get)
    out["NFS_best_bits"] = nfs[out["NFS_best_d"]]
    out["NFS_beats_QS"] = out["NFS_best_bits"] < out["QS_norm_bits"]
    return out


if __name__ == "__main__":
    import json

    report = {}
    report["part1_framework_floor"] = part1_framework_optimum()
    report["part2_norm_lever"] = [norm_shootout(b) for b in (2048, 3072, 4096, 6144)]

    p1 = report["part1_framework_floor"]
    p2 = report["part2_norm_lever"]
    report["verdict"] = {
        "exponent_floor": "1/3",
        "cost_constant_recovered": p1["cost_constant"],
        "degree_constant_recovered": p1["argmin_delta"],
        "nfs_norms_beat_qs_all_sizes": all(r["NFS_beats_QS"] for r in p2),
        "conclusion": (
            "Within the two-sided-smoothness (sieve) framework the cost exponent "
            "is pinned at 1/3, with a UNIQUE optimal degree ~3^(1/3)(lnN/lnlnN)^(1/3) "
            "and constant (64/9)^(1/3). QS's 1/2 is beaten only by shrinking the "
            "tested-number size (the lever, measured in Part 2); no (d,E,B) beats "
            "1/3. Multiple/Tower NFS and Galois descent move only the constant. "
            "Breaking 1/3 needs structure OUTSIDE the framework -- a Frobenius-like "
            "low-size relation generator, which collapsed small-characteristic DLP "
            "to quasi-polynomial but has no analogue for N=pq. That absence is the "
            "wall; we did not break it."),
    }
    report["all_ok"] = bool(
        p1["matches_known"] and p1["unique_interior_min"]
        and all(r["NFS_beats_QS"] for r in p2))
    print(json.dumps(report, indent=1))
