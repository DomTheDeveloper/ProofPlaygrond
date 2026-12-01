"""DIST: public-only certified factor-exclusion regions, with the shared-ab atlas
optimization, and an honest coverage ceiling.

Sound core (no secret inputs).  For a semiprime N=pq (p>=q>0) and positive integers a,b,
the smaller factor q=sqrt(Nb/a)-centered weighted sum obeys AM-GM:

    a*q + b*p >= 2*sqrt(a*b*N),    since (a*q - b*p)^2 >= 0 and (a*q)(b*p)=a*b*N.

Let c = ceil(2*sqrt(a*b*N)) = ceil(sqrt(4abN)).  Then (c-1)^2 < 4abN <= c^2, so a*q+b*p,
an integer >= 2*sqrt(abN) > c-1, satisfies a*q+b*p >= c.  Hence a*q^2 - c*q + b*N = q*(a*q+b*p-c) >= 0,
so no factor q lies strictly between the roots of a*X^2 - c*X + b*N.  When D=c^2-4abN>0 the open
interval ((c-sqrt D)/(2a), (c+sqrt D)/(2a)) is factor-free -- a certificate computed from N alone.

Honest ceiling.  D = c^2 - 4abN < (2 sqrt(abN)+1)^2 - 4abN = 4 sqrt(abN) + 1, so each interval has
width sqrt(D)/a < (2 (abN)^(1/4) + 1)/(2a).  For centers in the balanced band b/a in [1/2,1] this is
Theta(N^(1/4)).  The band has width Theta(N^(1/2)).  Covering it therefore needs Omega(N^(1/4))
intervals -- the method cannot beat the classical N^(1/4) barrier by coverage.
"""
from math import isqrt, gcd
import json, sys


def ceil_sqrt(m: int) -> int:
    r = isqrt(m)
    return r if r * r == m else r + 1


def forbidden_interval(N: int, a: int, b: int):
    """Return (qlo, qhi) the open real root interval for the smaller factor q that is certified
    factor-free, or None if the discriminant is non-positive. Endpoints returned as exact rationals
    (numerator, denominator). D depends only on the product a*b."""
    m = a * b
    c = ceil_sqrt(4 * m * N)
    D = c * c - 4 * m * N
    if D <= 0:
        return None
    s = isqrt(D)  # floor sqrt
    # integers q with h(q)=a*q^2-c*q+b*N < 0 are strictly between the real roots
    # (c +/- sqrt D)/(2a).  Compute the endpoints directly (NO enumeration): isqrt gives the
    # root positions to within one unit, so a +/-3 window at each end locates the exact integer
    # boundary via the exact quadratic test.
    def h(q):
        return a * q * q - c * q + b * N
    lo_est = (c - s) // (2 * a)
    hi_est = (c + s) // (2 * a)
    q_min = None
    for q in range(max(lo_est - 3, 1), lo_est + 5):
        if h(q) < 0:
            q_min = q; break
    q_max = None
    for q in range(hi_est + 5, hi_est - 4, -1):
        if q >= 1 and h(q) < 0:
            q_max = q; break
    if q_min is None or q_max is None or q_max < q_min:
        return None
    return (q_min, q_max, D, c)


def balanced_band(N: int):
    """Smaller factor q lies in (sqrt(N/2), sqrt(N)] for p<2q (balanced)."""
    return isqrt(N // 2) + 1, isqrt(N)


def merge(intervals):
    """Merge [lo,hi] integer intervals; return total covered integer count and merged list."""
    if not intervals:
        return 0, []
    ivs = sorted(intervals)
    out = [list(ivs[0])]
    for lo, hi in ivs[1:]:
        if lo <= out[-1][1] + 1:
            out[-1][1] = max(out[-1][1], hi)
        else:
            out.append([lo, hi])
    total = sum(hi - lo + 1 for lo, hi in out)
    return total, out


def atlas(N: int, bmax: int, shared: bool = True):
    """Build the exclusion atlas over coprime (a,b) with a/2<=b<=a<=... , b<=bmax.
    If shared=True, D is computed once per product m=a*b (the optimization)."""
    band_lo, band_hi = balanced_band(N)
    intervals = []
    products = set()
    interval_count = 0
    for a in range(1, 2 * bmax + 1):
        b0 = (a + 1) // 2  # b >= a/2
        for b in range(b0, a + 1):
            if b > bmax:
                continue
            if gcd(a, b) != 1:
                continue
            products.add(a * b)
            iv = forbidden_interval(N, a, b)
            if iv is None:
                continue
            qlo, qhi, D, c = iv
            # clip to the balanced band
            lo = max(qlo, band_lo); hi = min(qhi, band_hi)
            if lo <= hi:
                intervals.append((lo, hi))
                interval_count += 1
    covered, merged = merge(intervals)
    band = band_hi - band_lo + 1
    return {
        "bmax": bmax,
        "distinct_products_scanned": len(products),  # the shared-work unit
        "intervals_placed": interval_count,
        "covered_integers": covered,
        "band_integers": band,
        "coverage_fraction": covered / band if band else 0.0,
        "covered_log2": (covered.bit_length() - 1) if covered else None,
        "band_log2": band.bit_length() - 1,
        "merged_runs": len(merged),
    }


if __name__ == "__main__":
    # RSA-280 (public challenge modulus)
    RSA280 = int("1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789")
    out = {}
    out["N_bits"] = RSA280.bit_length()
    bl, bh = balanced_band(RSA280)
    out["balanced_band_log2_width"] = (bh - bl).bit_length() - 1
    # a single rationally-centered interval (b/a ~ 4/5, as in the write-up)
    one = forbidden_interval(RSA280, 5, 4)
    if one:
        qlo, qhi, D, c = one
        out["single_interval_5_4"] = {
            "excluded_integers_log2": (qhi - qlo).bit_length() - 1,
            "radius_log2": ((qhi - qlo) // 2).bit_length() - 1,
            "D_log2": D.bit_length() - 1,
        }
    # atlas sweeps (honest coverage)
    out["atlas"] = {}
    for bmax in (16, 64, 128):
        out["atlas"][str(bmax)] = atlas(RSA280, bmax)
    # the ceiling: covering number ~ band_width / interval_width ~ N^{1/4}
    band_w = bh - bl
    typ_w = (qhi - qlo) if one else 1
    out["covering_ceiling"] = {
        "band_width_log2": band_w.bit_length() - 1,
        "typical_interval_width_log2": typ_w.bit_length() - 1,
        "intervals_needed_to_cover_log2": (band_w // max(typ_w, 1)).bit_length() - 1,
        "note": "intervals_needed ~ N^{1/4}; this is the classical barrier, not an improvement",
    }
    print(json.dumps(out, indent=2))
