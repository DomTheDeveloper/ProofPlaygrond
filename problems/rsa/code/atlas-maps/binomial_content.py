"""Binomial-content factoring: a succinct polynomial valuation that IS Pollard-Strassen.

Two exact, public-only identities from the research thread, verified here -- and
the honest punchline that they collapse to the classical N^{1/4} box, so they
cannot beat it. This closes the "succinct polynomial-valuation formulation of
factoring" branch cleanly.

(1) FIRST SURVIVING COEFFICIENT. Let B_N(X) = (1+X)^N - 1 - X^N (mod N). For
    N=pq, q<p: its lowest nonzero coefficient is at X^q, and
        ord_X B_N = q,     gcd(N, [X^q] B_N) = p.
    (For 1<=k<q, k binom(N,k)=N binom(N-1,k-1) with k invertible mod N, so
    binom(N,k)=0 mod N; at k=q, Lucas gives binom(N,q)=p mod q, =0 mod p, a
    nonzero zero-divisor whose gcd with N is p.) Verified exactly.

(2) PREFIX CONTENT = POLLARD-STRASSEN. With
        C_N(K) = gcd(N, binom(N,1), ..., binom(N,K)),
    an exact three-state comparator holds:
        C_N(K) = N (K<q),   p (q<=K<p),   1 (K>=p),
    AND the cancellation
        C_N(K) = N / gcd(N, K!).
    So the smallest K with gcd(N,K!)>1 is the smallest prime factor q, and
    computing gcd(N,K!) by a product/remainder tree over 1..K and locating the
    gcd jump is EXACTLY Pollard-Strassen: O(N^{1/4}) bit complexity (realized in
    fast_comparator.py). The binomial / polynomial reformulation is the box in
    disguise -- it does not beat it, and it is worse than GNFS and Harvey N^{1/5}.

(3) FOLDING LOSES THE INFORMATION. Evaluating B_N(X) in the small ring
    R_m = (Z/NZ)[X]/(X^m - 1) stores only m coefficients, but folds the decisive
    coefficient at X^q together with X^{q+m}, X^{q+2m}, ...; the pollution
    destroys the factor signal unless m exceeds the (unknown) q ~ sqrt(N). We
    measure this: folding factors small N and fails as the factors grow -- a
    compression that throws away exactly what it needs.

Verified in __main__.
"""
from math import gcd, comb, factorial, isqrt


def B_first_coefficient(N, kmax):
    """(ord_X B_N, gcd(N,[X^ord])): scan binom(N,k) mod N for the first nonzero."""
    for k in range(1, kmax + 1):
        c = comb(N, k) % N
        if c:
            return k, gcd(N, c)
    return None, None


def prefix_content(N, K):
    g = N
    for k in range(1, K + 1):
        g = gcd(g, comb(N, k) % N)
        if g == 1:
            break
    return g


def prefix_content_via_factorial(N, K):
    return N // gcd(N, factorial(K))


def smallest_K_gcd_factorial(N, cap):
    """Smallest K with gcd(N, K!) > 1  == the smallest prime factor (naive scan;
    the Pollard-Strassen product tree does this in O(N^{1/4})). Returns (K, factor)."""
    prod = 1
    for K in range(1, cap + 1):
        prod = prod * K % N
        g = gcd(prod, N)
        if 1 < g < N:
            return K, g
    return None, None


# ---------------------------------------------------------------------------
# Folding: evaluate B_N(X) in R_m = (Z/NZ)[X]/(X^m - 1).  Info-loss demo.
# ---------------------------------------------------------------------------

def _cyc_mul(A, B, m, N):
    C = [0] * m
    for i, ai in enumerate(A):
        if ai:
            for j, bj in enumerate(B):
                C[(i + j) % m] = (C[(i + j) % m] + ai * bj) % N
    return C


def _cyc_pow1plusX(N, m):
    """(1+X)^N in R_m by square-and-multiply."""
    base = [0] * m
    base[0] = 1 % N
    base[1 % m] = (base[1 % m] + 1) % N
    result = [0] * m
    result[0] = 1 % N
    e = N
    while e:
        if e & 1:
            result = _cyc_mul(result, base, m, N)
        e >>= 1
        if e:
            base = _cyc_mul(base, base, m, N)
    return result


def fold_factor(N, m):
    """Evaluate B_N in R_m and gcd each coefficient with N; return a factor or None."""
    poly = _cyc_pow1plusX(N, m)                 # (1+X)^N mod (X^m-1)
    poly[0] = (poly[0] - 1) % N                 # minus 1
    poly[N % m] = (poly[N % m] - 1) % N         # minus X^N  (folds to X^{N mod m})
    for c in poly:
        g = gcd(c, N)
        if 1 < g < N:
            return g
    return None


if __name__ == "__main__":
    import json
    from random import Random

    def _is_prime(n):
        if n < 2:
            return False
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if n % p == 0:
                return n == p
        d, s = n - 1, 0
        while d % 2 == 0:
            d //= 2
            s += 1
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

    rng = Random(13)

    def rp(bits):
        while True:
            n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if _is_prime(n):
                return n

    report = {}

    # (1) first-coefficient theorem: ord_X B_N = q, gcd(N,[X^q]) = p
    ok1 = 0
    for _ in range(150):
        q, p = rp(7), rp(8)
        while p == q:
            p = rp(8)
        if q > p:
            p, q = q, p
        N = p * q
        k, g = B_first_coefficient(N, p + 1)
        if k == q and g == p:
            ok1 += 1
    report["first_coefficient_theorem"] = {"ok": ok1, "of": 150}

    # (2) prefix content = N/gcd(N,K!), three-state, and = Pollard-Strassen
    ok2 = 0
    states_ok = 0
    for _ in range(150):
        q, p = rp(7), rp(8)
        while p == q:
            p = rp(8)
        if q > p:
            p, q = q, p
        N = p * q
        allK = all(prefix_content(N, K) == prefix_content_via_factorial(N, K)
                   for K in (q - 1, q, q + 1, p - 1, p, p + 1))
        if allK:
            ok2 += 1
        if (prefix_content(N, q - 1) == N and prefix_content(N, q) == p
                and prefix_content(N, p) == 1):
            states_ok += 1
    report["prefix_content_identity"] = {"C_N(K)==N/gcd(N,K!)": ok2,
                                         "three_state_N_p_1": states_ok, "of": 150}

    # the Pollard-Strassen punchline: smallest K with gcd(N,K!)>1 == smaller prime
    ps_ok = 0
    for _ in range(40):
        q, p = rp(10), rp(10)
        while p == q:
            p = rp(10)
        if q > p:
            p, q = q, p
        N = p * q
        K, f = smallest_K_gcd_factorial(N, p + 2)
        if K == q and f == q:
            ps_ok += 1
    report["pollard_strassen_equivalence"] = {
        "smallest_K_with_gcd(N,K!)>1 == smaller_prime": ps_ok, "of": 40,
        "note": "gcd(N,K!) via product/remainder tree + gcd-jump location IS "
                "Pollard-Strassen, O(N^{1/4}) (fast_comparator.py). The binomial "
                "reformulation is the box in disguise; not below it."}

    # (3) folding loses the factor signal as N grows (matches the reported pattern)
    fold_rows = []
    for nb in (12, 16, 24, 32, 48):
        half = nb // 2
        ok = 0
        for _ in range(20):
            q, p = rp(half), rp(half)
            while p == q:
                p = rp(half)
            N = p * q
            found = False
            for m in range(2, 33):
                if fold_factor(N, m):
                    found = True
                    break
            ok += found
        fold_rows.append({"bits": nb, "folded_factored": ok, "of": 20})
    report["folding_info_loss"] = {
        "rows": fold_rows,
        "note": "R_m=(Z/NZ)[X]/(X^m-1) folds [X^q] with [X^{q+m}],... ; the "
                "pollution destroys the factor signal unless m > q ~ sqrt(N). "
                "Compression that discards exactly the needed coefficient."}

    report["honest_verdict"] = (
        "B_N(X) and C_N(K) are exact public-only factoring observables -- and the "
        "cancellation C_N(K)=N/gcd(N,K!) proves the whole succinct-polynomial / "
        "binomial family IS Pollard-Strassen, O(N^{1/4}): the box, worse than GNFS "
        "(2^83) and Harvey N^{1/5}. Folding into a small ring loses the factor "
        "coefficient. No route below the box here; RSA-280 stands. (The parallel "
        "session's PR #273 already Lean-audited the paired/spectral/conic decoders.)")
    report["all_ok"] = bool(ok1 == 150 and ok2 == 150 and states_ok == 150
                            and ps_ok == 40
                            and fold_rows[0]["folded_factored"] > 0
                            and fold_rows[-1]["folded_factored"] == 0)
    print(json.dumps(report, indent=1))
