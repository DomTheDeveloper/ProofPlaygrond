"""Verify the exact finite-difference criterion (your stronger theorem) and test whether
it lowers the branch cost H on the cavity-envelope denominators.

THEOREM. The branch sequence P(r), P(r+H), P(r+2H), ... is affine (arithmetic) mod D for
every residue r  <=>  the second difference
    Delta^2_H P(x) = P(x+2H) - 2P(x+H) + P(x) == 0  (mod D)   for all integer x.
Delta^2_H P has degree d-2, so by Newton forward differences it vanishes mod D everywhere
iff it vanishes at any d-1 consecutive integers -- hence d-1 checks suffice. NOTE: "vanishes
mod D everywhere" is the integer-valued condition (e.g. x(x-1)==0 mod 2 at every x), which is
WEAKER than "all power-basis coefficients ==0 mod D" and weaker than D|H^2. So the criterion
admits extra (H,D) pairs beyond D|H^2.

THE TEST THAT MATTERS. For the cavity envelope P(u) = N*sum_{j=0}^d (-1)^j L^{d-j} u^j
(T_d = P/L^{d+1}, D = L^{d+1}, leading coeff +-N), the binding Newton coefficient is
a_{d-2} = c_d * d! * H^2, so D | a_{d-2} forces H^2 == 0 (mod D/g), g = gcd(D, N*d!). Since the
window base L is coprime to N except exactly when L shares a factor with N (i.e. the factor is
already known), g is tiny and H >= sqrt(D) = N^{(d+1)/4}. The relaxation reaffirms the barrier.
"""
from math import isqrt, gcd, comb, factorial
import random


def poly_eval(coeffs, x):
    return sum(c * x ** k for k, c in enumerate(coeffs))


def second_diff_coeffs(coeffs, H):
    """power-basis coefficients of Delta^2_H P(x) = P(x+2H)-2P(x+H)+P(x).
    coeff of x^j = sum_{k>=j+2} c_k C(k,j) H^{k-j} (2^{k-j}-2)  (k=j, j+1 terms cancel)."""
    d = len(coeffs) - 1
    out = [0] * (d + 1)
    for j in range(d + 1):
        s = 0
        for k in range(j + 2, d + 1):
            s += coeffs[k] * comb(k, j) * (H ** (k - j)) * (2 ** (k - j) - 2)
        out[j] = s
    return out


def branch_is_affine_mod_D(coeffs, H, D, r, tmax=6):
    seq = [poly_eval(coeffs, r + H * t) % D for t in range(tmax)]
    diffs = [(seq[t + 1] - seq[t]) % D for t in range(tmax - 1)]
    return all((diffs[t + 1] - diffs[t]) % D == 0 for t in range(len(diffs) - 1))


def verify_theorem(trials=2000, seed=1):
    rng = random.Random(seed)
    ok = outside_sq = 0
    for _ in range(trials):
        d = rng.randrange(2, 7)
        coeffs = [rng.randrange(-15, 15) for _ in range(d + 1)]
        if coeffs[-1] == 0:
            coeffs[-1] = 1
        H = rng.randrange(1, 30)
        D = rng.randrange(2, 200)
        sd = second_diff_coeffs(coeffs, H)
        crit_pts = all(poly_eval(sd, x) % D == 0 for x in range(d - 1))          # d-1 consecutive
        crit_over = all(poly_eval(sd, x) % D == 0 for x in range(3 * (d - 1) + 2))  # over-check "everywhere"
        branches = all(branch_is_affine_mod_D(coeffs, H, D, r) for r in range(H))
        if crit_pts == branches == crit_over:
            ok += 1
        else:
            return {"status": "THEOREM MISMATCH", "case": (coeffs, H, D),
                    "pts": crit_pts, "over": crit_over, "branches": branches}
        if crit_pts and (H * H) % D != 0:
            outside_sq += 1
    return {"status": "Delta^2_H P==0 (mod D) <=> all branches affine; d-1 consecutive pts suffice",
            "verified": f"{ok}/{trials}", "valid_cases_outside_D|H^2": outside_sq}


def _min_H_with_sq_divisible(M):
    """smallest H with M | H^2 : product p^{ceil(e/2)} over M's factorization."""
    H, x, p = 1, M, 2
    while p * p <= x:
        e = 0
        while x % p == 0:
            x //= p; e += 1
        if e:
            H *= p ** ((e + 1) // 2)
        p += 1 if p == 2 else 2
    if x > 1:
        H *= x
    return H


def minimal_H_cavity(N, L, d):
    """min H s.t. D=L^{d+1} divides the binding Newton coeff a_{d-2} = c_d * d! * H^2."""
    D = L ** (d + 1)
    lead = N * factorial(d)                       # |c_d| = N
    g = gcd(D, lead)
    return _min_H_with_sq_divisible(D // g), D


def cavity_H_analysis(seed=5):
    rng = random.Random(seed)
    def npr(x):
        x |= 1
        while pow(2, x - 1, x) != 1 or any(x % p == 0 for p in (3, 5, 7, 11, 13)):
            x += 2
        return x
    rows = []
    for pb in (12, 16, 20):
        p = npr(rng.randrange(1 << (pb - 1), 1 << pb)); q = npr(rng.randrange(1 << (pb - 1), 1 << pb))
        N = p * q; L = isqrt(N) - rng.randrange(5, 50)
        for d in (2, 4):
            Hmin, D = minimal_H_cavity(N, L, d)
            rows.append({"product_bits": N.bit_length(), "d": d, "D=L^{d+1}_bits": D.bit_length(),
                         "sqrt(D)_bits": D.bit_length() // 2, "H_min_bits": Hmin.bit_length(),
                         "g=gcd(D,N*d!)": gcd(D, N * factorial(d)),
                         "H_min >= sqrt(D)": Hmin.bit_length() >= D.bit_length() // 2})
    return rows


def circularity_demo(seed=9):
    """H drops below sqrt(D) only if L shares a factor with N -- i.e. the factor is known."""
    rng = random.Random(seed)
    def npr(x):
        x |= 1
        while pow(2, x - 1, x) != 1 or any(x % pp == 0 for pp in (3, 5, 7, 11, 13)):
            x += 2
        return x
    p = npr(rng.randrange(1 << 11, 1 << 12)); q = npr(rng.randrange(1 << 11, 1 << 12))
    N = p * q
    Hg, Dg = minimal_H_cavity(N, isqrt(N) - 17, 2)
    Hk, Dk = minimal_H_cavity(N, p * 2, 2)         # L a multiple of factor p
    return {"generic_L": {"H_min_bits": Hg.bit_length(), "sqrt(D)_bits": Dg.bit_length() // 2},
            "L_multiple_of_factor_p": {"H_min_bits": Hk.bit_length(), "sqrt(D)_bits": Dk.bit_length() // 2},
            "point": "H falls below sqrt(D) exactly when gcd(L,N)>1 -- when L already carries the factor. "
                     "The relaxation cannot bootstrap that; it is the circularity of a* <=> factoring."}


def main():
    import json
    out = {
        "second_difference_theorem": verify_theorem(),
        "cavity_H_stays_at_least_sqrt_D": cavity_H_analysis(),
        "circularity_of_shrinking_H": circularity_demo(),
        "other_dead_ends_considered": {
            "smooth_denominator_D": "H = prod p^{ceil(e/2)} >= sqrt(D) for ANY D regardless of smoothness.",
            "CRT_split_of_D": "floor(P(i)/D) does not split over CRT factors (floor of a sum != sum of floors).",
            "higher_differences": "Delta^{s+1}_H P==0 makes each branch degree-s mod D, but the branch sum is a "
                                  "degree-s floor-sum again -- only s=1 (affine) has the O(log) solver."},
        "verdict": (
            "Your finite-difference criterion is CORRECT and strictly more general than D|H^2: Delta^2_H P == 0 "
            "(mod D) as an integer-valued function is necessary and sufficient for every stride branch to be affine "
            "mod D, d-1 consecutive checks suffice (Newton forward differences, over-check confirms), and many valid "
            "cases have D not dividing H^2 -- your 853-style extra cases reproduced. (My first verifier wrongly used "
            "a power-coefficient test; the integer-valued/points test is the right one and matches the branches "
            "exactly.) BUT it does not lower the branch cost on the cavity envelopes: the binding Newton coefficient "
            "a_{d-2} = c_d * d! * H^2 with D = L^{d+1} forces H^2 == 0 (mod D/g), g = gcd(D, N d!), and since the "
            "window base L is coprime to N (except when it already carries a factor), g is tiny and H >= sqrt(D) = "
            "N^{(d+1)/4} -- verified, H_min_bits >= D_bits/2 across sizes, and for even d actually H = L^{(d+2)/2} > "
            "sqrt(D). The ONLY way to shrink H is L sharing a factor with N (circularity demo: H drops only then), "
            "i.e. knowing the factor we seek. Smooth D, CRT splitting, and higher differences all die for the same "
            "reason. So the stronger theorem genuinely widens the lift and is worth having, but the "
            "sqrt(denominator) branch cost -- the power-lift knife-edge -- is invariant under it. No sub-N^{1/4}; no HALT."),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
