"""Independently reproduce the checkable claims in the RSA-1024 sieve study, and
push the a* analysis further. Honest: most of the study's results are NULLS that
confirm the barrier; we verify them rather than inflate them.

1. Exact midpoint-offset identity  M - sqrt(N) = (p-q)^2 / (4(M+sqrt N)),  M=(p+q)/2.
2. Symmetric-form redundancy: a symmetric squared-distance form A(p^2+q^2)+BN
   depends on a candidate midpoint x only through x^2-N, so it cannot refine the
   Fermat square test -- it eliminates ZERO additional candidates.
3. The "both primes start with binary 11" pattern: on the narrower ratio range
   1<p/q<4/3 (both prefix-11) more expressions have a provably constant floor,
   and the max constant floor value is larger, than on 1<p/q<2.
4. The 8-vs-12 surviving-class feature does NOT predict midpoint location
   (consistent with a* <=> factoring).
"""
import json
import random
from fractions import Fraction
from math import gcd, isqrt, log

from found_two_verify import primes_up_to, COORDS, quad_form, _val


def _is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _next_prime(n):
    n += 1
    if n <= 2:
        return 2
    if n % 2 == 0:
        n += 1
    while not _is_prime(n):
        n += 2
    return n


def prime_with_prefix11(bits, rng):
    """A prime in [3*2^{bits-2}, 2^bits): binary representation starts with 11."""
    lo, hi = 3 << (bits - 2), (1 << bits) - 1
    return _next_prime(rng.randrange(lo, hi))


# ---- 1. exact offset identity -------------------------------------------------
def offset_identity(trials=3000, bits=64):
    rng = random.Random(1)
    ok = 0
    for _ in range(trials):
        p = _next_prime(rng.randrange(1 << (bits - 1), 1 << bits))
        q = _next_prime(rng.randrange(1 << (bits - 1), 1 << bits))
        if p == q:
            continue
        N = p * q
        M = (p + q) // 2            # p,q odd => integer
        u = (p - q) // 2
        # exact integer identity: M^2 - N = u^2  <=>  (M-sqrtN)(M+sqrtN)=u^2
        if M * M - N != u * u:
            return {"status": "FAIL", "case": (p, q)}
        ok += 1
    return {"identity": "M^2 - N = ((p-q)/2)^2  (=> M-sqrtN = (p-q)^2/(4(M+sqrtN)))",
            "verified_pairs": ok, "exact": True}


# ---- 2. symmetric-form redundancy --------------------------------------------
def symmetric_forms():
    """Distinct quadratic forms (A,B,C) from the 45 Found-2 expressions; mark
    symmetric ones (A==C, invariant under p<->q)."""
    from itertools import combinations
    PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    forms = [f for _, f in COORDS]
    seen = {}
    for sel in combinations(range(6), 4):
        cs = [forms[i] for i in sel]
        for (a, b), (c, d) in PAIRINGS:
            A, B, C = quad_form(cs[a], cs[b], cs[c], cs[d])
            key = (A, B, C)
            seen[key] = seen.get(key, 0) + 1
    distinct = list(seen)
    symmetric = [(A, B, C) for (A, B, C) in distinct if A == C]
    return distinct, symmetric


def symmetric_redundancy(moduli, n_keys=16, bits=20):
    """For symmetric forms A(p^2+q^2)+BN, count midpoint candidates the Fermat
    square test (x^2-N in QR) keeps vs the form's residue test keeps. The form
    depends on x only via x^2-N, so it removes ZERO extra candidates."""
    rng = random.Random(7)
    _, symmetric = symmetric_forms()
    comparisons = extra_removed = 0
    for _ in range(n_keys):
        p = _next_prime(rng.randrange(1 << (bits - 1), 1 << bits))
        q = _next_prime(rng.randrange(1 << (bits - 1), 1 << bits))
        N = p * q
        for mod in moduli:
            if gcd(mod, N) != 1:
                continue
            squares = {x * x % mod for x in range(mod)}
            # Fermat survivors: x with x^2-N a square mod mod
            fermat = {x for x in range(mod) if (x * x - N) % mod in squares}
            for (A, B, C) in symmetric:
                # form value at candidate x: A*(p^2+q^2)+B*pq evaluated with
                # p^2+q^2 = 4x^2-2N (true at x=M); form residue set over x:
                Af = int(A); Bf = int(B)
                # the "form test": value is one the form actually takes at a real
                # midpoint, i.e. value in {A(4y^2-2N)+BN mod mod : y^2-N square}.
                allowed = {(Af * (4 * y * y - 2 * N) + Bf * N) % mod
                           for y in range(mod) if (y * y - N) % mod in squares}
                form_pass = {x for x in range(mod)
                             if (Af * (4 * x * x - 2 * N) + Bf * N) % mod in allowed}
                comparisons += 1
                extra_removed += len(fermat - form_pass)   # Fermat-survivors the form kills
    return {"symmetric_forms": len(symmetric), "moduli": len(moduli),
            "comparisons": comparisons, "extra_candidates_removed": extra_removed,
            "redundant_zero_extra": extra_removed == 0}


# ---- 3. prefix-11 constant floors --------------------------------------------
def const_floor_value(A, B, C, r0, r1):
    """floor(A r + B + C/r) constant on open (r0,r1)? return value or None."""
    A, B, C = float(A), float(B), float(C)
    f = lambda r: A * r + B + C / r
    eps = 1e-9
    pts = [f(r0 + eps), f(r1 - eps)]
    if A != 0 and C != 0 and (C / A) > 0:
        rc = (C / A) ** 0.5
        if r0 + eps < rc < r1 - eps:
            pts.append(f(rc))
    import math
    lo, hi = min(pts), max(pts)
    return math.floor(lo) if math.floor(lo) == math.floor(hi) else None


def prefix11_floors(coef=32):
    """Sweep integer forms k*(r+1/r)+j and A r+B+C/r; count constant-floor forms and
    the max constant floor value on (1,2) [broad balance] vs (1,4/3) [both prefix 11]."""
    def scan(r0, r1):
        count, maxv = 0, None
        vals = set()
        for A in range(0, coef + 1):
            for C in range(0, coef + 1):
                for B in range(-coef, coef + 1):
                    if A == 0 and C == 0:
                        continue
                    v = const_floor_value(A, B, C, r0, r1)
                    if v is not None and v >= 0:
                        count += 1; vals.add(v)
                        maxv = v if maxv is None else max(maxv, v)
        return count, maxv, len(vals)
    broad = scan(1.0, 2.0)
    prefix11 = scan(1.0, 4.0 / 3.0)
    return {"ratio_range_broad_balance": "1<p/q<2", "ratio_range_prefix11": "1<p/q<4/3 (both start 11)",
            "broad_(count,maxfloor,distinct_values)": broad,
            "prefix11_(count,maxfloor,distinct_values)": prefix11,
            "narrower_admits_more_and_higher": prefix11[0] > broad[0] and (prefix11[1] or 0) > (broad[1] or 0),
            "maxfloor_ratio": round((prefix11[1] or 0) / (broad[1] or 1), 2),
            "caveat": ("'both primes start with 11' is FACTOR information, not N-only: using it to narrow the "
                       "midpoint interval means guessing the top bits of p,q, which costs 2^j for j guessed bits "
                       "-- the Coppersmith/de-Weger known-high-bits regime, no free lunch. The exact multiplier "
                       "depends on the expression family swept; the direction (narrower ratio -> higher constant "
                       "floors) is the robust, reproduced fact.")}


# ---- 4. the 8-vs-12 feature does not predict midpoint location ----------------
def survivor_classes_8or12(N):
    """# midpoint classes M with M^2==((N+1)/2)^2 (mod 144) surviving (8 or 12)."""
    if N % 2 == 0:
        return None
    rhs = ((N + 1) // 2) ** 2 % 144
    return sum(1 for M in range(144) if (M * M) % 144 == rhs)


def feature_8v12(n_keys=512, bits=40):
    """Correlate the 8/12 class feature with normalized midpoint location
    (M-sqrtN)/(interval). Expect ~0 (no predictive value)."""
    rng = random.Random(20261201)
    feats, locs = [], []
    for _ in range(n_keys):
        p = _next_prime(rng.randrange(1 << (bits - 1), 1 << bits))
        q = _next_prime(rng.randrange(1 << (bits - 1), 1 << bits))
        if p == q:
            continue
        N = p * q
        c = survivor_classes_8or12(N)
        if c is None:
            continue
        M = (p + q) // 2
        root = isqrt(N)
        # public interval upper end ~ (N/lower+lower)/2 with lower=2^{bits-1}
        lower = 1 << (bits - 1)
        hi = (lower + N // lower) // 2
        loc = (M - root) / max(hi - root, 1)
        feats.append(float(c)); locs.append(loc)
    n = len(feats)
    mf = sum(feats) / n; ml = sum(locs) / n
    cov = sum((f - mf) * (l - ml) for f, l in zip(feats, locs))
    vf = sum((f - mf) ** 2 for f in feats); vl = sum((l - ml) ** 2 for l in locs)
    r = cov / (vf * vl) ** 0.5 if vf > 0 and vl > 0 else 0.0
    # mean location error with/without the feature (feature = class mean predictor)
    base_err = sum(abs(l - ml) for l in locs) / n
    by_class = {}
    for f, l in zip(feats, locs):
        by_class.setdefault(f, []).append(l)
    pred = {k: sum(v) / len(v) for k, v in by_class.items()}
    feat_err = sum(abs(l - pred[f]) for f, l in zip(feats, locs)) / n
    return {"keys": n, "correlation_feature_vs_location": round(r, 4),
            "mean_loc_error_no_feature_pct": round(100 * base_err, 2),
            "mean_loc_error_with_feature_pct": round(100 * feat_err, 2),
            "feature_helps": feat_err < base_err - 0.005}


def main():
    moduli = [3, 5, 7, 9, 11, 13, 16, 17, 19, 23, 25, 29, 31, 37, 41, 43, 47]  # 17 moduli
    out = {
        "offset_identity": offset_identity(),
        "symmetric_form_redundancy": symmetric_redundancy(moduli),
        "prefix11_constant_floors": prefix11_floors(),
        "feature_8v12_location": feature_8v12(),
    }
    out["summary"] = {
        "offset_exact": out["offset_identity"]["exact"],
        "symmetric_forms_remove_zero_extra": out["symmetric_form_redundancy"]["redundant_zero_extra"],
        "prefix11_more_constant_floors": out["prefix11_constant_floors"]["narrower_admits_more_and_higher"],
        "8v12_feature_useless": not out["feature_8v12_location"]["feature_helps"],
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
