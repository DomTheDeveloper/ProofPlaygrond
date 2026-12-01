"""The factor sum as a public count C(N): exact, elegant -- and factoring-complete.

Verifies the identities proposed in the research thread, and runs the Fourier /
quadratic-Gauss-sum attack on C(N) to show HONESTLY where the cost hides.

IDENTITY A (public collision count).  For N = p q, distinct odd primes,
    C(N) = #{ (x,y) in (Z/NZ)^2 : x^2 ≡ y^2 (mod N) } = (2p-1)(2q-1)
         = 4N - 2(p+q) + 1,   so   p+q = (4N + 1 - C(N)) / 2.
Proof: u=x-y, v=x+y is a bijection mod odd N; x^2≡y^2 <=> uv≡0; CRT gives
(2p-1)(2q-1).  C(N) is defined from N ALONE -- no secret in the input.

IDENTITY B (exact modular density, replaces the empirical "~1 bit/prime").  For
an odd prime ell not dividing N, the number of surviving factor-sum residues
s mod ell (those with s^2-4N a square mod ell) is EXACTLY
    R_ell(N) = ( ell + legendre(N, ell) ) / 2,
so the surviving density over a CRT period is  prod_ell (ell + (N|ell))/(2 ell).

IDENTITY C (Dedekind HiLo given the secret D = s(p,q)+s(q,p)).  With the PUBLIC
    T_N(x) = (x^2 + N^2/x^2 + 1 - 3N) / (12N),
HiLo(N,x) = sign(D - T_N(x)) is +1 if the smaller factor is below x, -1 if above,
0 at the factor.  (Because T_N(q) = D exactly, and x^2+N^2/x^2 is monotone on
(0, sqrt N).)  A certified approx of D to < 1/(4 sqrt N) suffices to round p+q.

THE HONEST POINT.  A, B, C are all exact.  But EVALUATING C(N) (equivalently D)
is itself factoring: C(N) = 4N-2(p+q)+1, so a fast C(N) IS a fast factor-sum.
The Fourier route  C(N) = (1/N) sum_t |g(t,N)|^2,  g(t,N)=sum_x e(t x^2 / N),
is exact, but the deviation of C(N) from phi(N) is carried ENTIRELY by the
"secret frequencies" t that share a factor with N -- and gcd(t,N)>1 at such a t
*is* a factor.  So the sum costs O(N) (exponential) or stumbles on a factor.
Counting C(N) is not a new target; it is factoring wearing a counting hat.

All verified in __main__.
"""
import cmath
from math import gcd, isqrt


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


# ---------------------------------------------------------------------------
# Identity A: the public collision count.
# ---------------------------------------------------------------------------

def collision_count_bruteforce(N):
    """#{(x,y): x^2≡y^2 mod N} by the O(N) root count (small N)."""
    from collections import Counter
    sq = Counter((x * x) % N for x in range(N))
    return sum(v * v for v in sq.values())    # pairs with equal squares


def collision_count_formula(p, q):
    return (2 * p - 1) * (2 * q - 1)


def factor_sum_from_C(N, C):
    return (4 * N + 1 - C) // 2


def factor_from_C(N, C):
    s = factor_sum_from_C(N, C)
    disc = s * s - 4 * N
    r = isqrt(disc)
    if r * r != disc:
        return None
    return ((s + r) // 2, (s - r) // 2)


# ---------------------------------------------------------------------------
# Identity B: exact surviving-residue density.
# ---------------------------------------------------------------------------

def R_ell(N, ell):
    """Exact #{s mod ell : s^2 - 4N is a square mod ell} = (ell + (N|ell))/2."""
    return (ell + legendre(N, ell)) // 2


def R_ell_bruteforce(N, ell):
    squares = {(t * t) % ell for t in range(ell)}
    return sum(1 for s in range(ell) if (s * s - 4 * N) % ell in squares)


def surviving_density(N, primes):
    """Exact surviving density over the CRT period of the given primes."""
    d = 1.0
    for ell in primes:
        if N % ell:
            d *= R_ell(N, ell) / ell
    return d


# ---------------------------------------------------------------------------
# Identity C: the Dedekind HiLo comparator (given the secret D).
# ---------------------------------------------------------------------------

def T_N(N, x):
    """Public comparator curve T_N(x) = (x^2 + N^2/x^2 + 1 - 3N)/(12N) as a float."""
    return (x * x + (N * N) / (x * x) + 1 - 3 * N) / (12 * N)


def dedekind_D(p, q):
    """The secret D = s(p,q)+s(q,p) = -1/4 + (p^2+q^2+1)/(12 pq), as a float."""
    N = p * q
    return -0.25 + (p * p + q * q + 1) / (12 * N)


def hilo_bisect_given_D(N, D):
    """Locate the smaller factor by bisection using HiLo = sign(D - T_N(x))."""
    lo, hi = 2, isqrt(N)
    while lo <= hi:
        mid = (lo + hi) // 2
        if N % mid == 0:                      # landed on it
            return mid
        # sign(D - T_N(mid)): >0 => factor below mid, <0 => above
        if D - T_N(N, mid) > 0:
            hi = mid - 1
        else:
            lo = mid + 1
    return None


# ---------------------------------------------------------------------------
# The Fourier / Gauss-sum attack on C(N) -- and where the cost hides.
# ---------------------------------------------------------------------------

def gauss_sum(t, N):
    """g(t,N) = sum_{x<N} exp(2 pi i t x^2 / N)  (complex, for small N)."""
    s = 0j
    for x in range(N):
        s += cmath.exp(2j * cmath.pi * t * (x * x % N) / N)
    return s


def C_via_fourier(N):
    """C(N) = (1/N) sum_t |g(t,N)|^2, and the contribution by gcd(t,N) class."""
    classes = {}
    total = 0.0
    for t in range(N):
        g2 = abs(gauss_sum(t, N)) ** 2
        total += g2
        d = gcd(t, N)
        classes[d] = classes.get(d, 0.0) + g2
    return total / N, {k: v / N for k, v in classes.items()}


def gauss_energy_is_N_gcd(N):
    """Verify |g(a,N)|^2 == N * gcd(a,N) for all a (the key identity)."""
    return all(abs(abs(gauss_sum(a, N)) ** 2 - N * gcd(a, N)) < 1e-6
               for a in range(N))


def gcd_sum(N):
    """Pillai's gcd-sum: sum_{a=0}^{N-1} gcd(a,N).  Equals C(N)."""
    return sum(gcd(a, N) for a in range(N))


def first_anomalous_frequency(N):
    """The smallest a >= 2 whose Fourier energy exceeds 1, i.e. gcd(a,N) > 1.

    |g(a,N)|^2/N = gcd(a,N): energy > 1  <=>  gcd(a,N) > 1  <=>  a is a multiple
    of a prime factor.  The SMALLEST such a is the smallest prime factor itself.
    Returns (a, gcd(a,N), scan_cost) -- scan_cost is how many a we examined, i.e.
    trial division, O(smallest prime) = O(sqrt N) for a balanced semiprime.
    """
    a = 2
    while a < N:
        g = gcd(a, N)
        if g > 1:
            return a, g, a - 1       # a-1 frequencies had energy exactly 1
        a += 1
    return None, 1, N - 1


if __name__ == "__main__":
    import json
    from random import Random

    rng = Random(9)
    report = {}

    def rp(bits):
        while True:
            n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if _is_prime(n):
                return n

    # (A) public collision count C(N) = (2p-1)(2q-1), and factor recovery
    A_ok = fac_ok = 0
    for _ in range(120):
        p, q = rp(rng.randint(5, 9)), rp(rng.randint(5, 9))
        while q == p:
            q = rp(7)
        N = p * q
        C = collision_count_formula(p, q)
        if collision_count_bruteforce(N) == C == 4 * N - 2 * (p + q) + 1:
            A_ok += 1
        if set(factor_from_C(N, C)) == {p, q}:
            fac_ok += 1
    report["identityA_collision_count"] = {"ok": A_ok, "total": 120,
                                           "factor_recovery": fac_ok}

    # (B) exact density theorem R_ell = (ell + (N|ell))/2 vs brute force
    B_ok = B_tot = 0
    for _ in range(422):
        p, q = rp(8), rp(8)
        while q == p:
            q = rp(8)
        N = p * q
        ell = rng.choice([x for x in range(3, 200) if _is_prime(x) and N % x])
        B_tot += 1
        if R_ell(N, ell) == R_ell_bruteforce(N, ell):
            B_ok += 1
    report["identityB_density_theorem"] = {"ok": B_ok, "total": B_tot}
    # show the density product is ~2^-k with the exact Legendre correction
    p, q = rp(20), rp(20)
    Nbig = p * q
    primes = [x for x in range(3, 120) if _is_prime(x) and Nbig % x]
    report["identityB_density_example"] = {
        "primes": len(primes),
        "exact_density": f"{surviving_density(Nbig, primes):.3e}",
        "2^-k": f"{2.0**-len(primes):.3e}"}

    # (C) Dedekind HiLo comparator given the secret D locates the factor
    C_ok = 0
    for _ in range(40):
        p, q = rp(rng.randint(12, 20)), rp(rng.randint(12, 20))
        while q == p:
            q = rp(16)
        N = p * q
        D = dedekind_D(p, q)
        f = hilo_bisect_given_D(N, D)
        if f in (p, q):
            C_ok += 1
    report["identityC_hilo_given_D"] = {"ok": C_ok, "total": 40,
                                        "note": "needs the SECRET D; T_N(x) is public"}

    # (Fourier/Pillai) C(N) via Gauss sums = sum of gcd(a,N); and anomaly location
    gauss_ok = []
    for (p0, q0) in [(5, 3), (7, 5), (11, 7)]:
        Nf = p0 * q0
        cval, classes = C_via_fourier(Nf)
        gauss_ok.append({
            "N": Nf, "p": p0, "q": q0,
            "|g(a,N)|^2==N*gcd(a,N)": gauss_energy_is_N_gcd(Nf),
            "C_via_gauss": round(cval, 3),
            "C=sum_gcd(a,N) (Pillai)": gcd_sum(Nf),
            "C_formula": collision_count_formula(p0, q0),
            "energy_levels(by gcd)": {str(k): round(v, 2) for k, v in sorted(classes.items())}})
    report["fourier_pillai"] = gauss_ok

    # The honest crux: "find the first frequency with energy > 1" == trial division.
    anomaly_rows = []
    for bits in (16, 20, 24, 28):
        p, q = rp(bits // 2), rp(bits // 2)
        while q == p:
            q = rp(bits // 2)
        N = p * q
        a, g, scan = first_anomalous_frequency(N)
        anomaly_rows.append({
            "N_bits": N.bit_length(), "first_anomaly_a": a, "gcd=factor": g,
            "is_smallest_prime_factor": g == min(p, q),
            "frequencies_scanned": scan, "~sqrt(N)": round(N ** 0.5)})
    report["anomaly_location_is_trial_division"] = {
        "rows": anomaly_rows,
        "finding": ("|g(a,N)|^2/N = gcd(a,N), so 'energy > 1' <=> gcd(a,N) > 1 <=> a "
                    "is a multiple of a prime factor. The FIRST such a is the "
                    "smallest prime factor itself, and locating it by scan is "
                    "trial division: O(smallest prime) = O(sqrt N), the exponential "
                    "wall (worse than GNFS). The anomalies' sparsity (density "
                    "~(p+q)/N ~ 2/sqrt N) IS the hardness of factoring -- the Pillai "
                    "/ Gauss-sum identity states it in the cleanest form, it does not "
                    "evade it. No cheaper-than-sqrt-N anomaly locator is known; one "
                    "would be a factoring breakthrough.")}

    report["honest_summary"] = (
        "C(N), D, and HiLo are exact and N-only in FORM, but EVALUATING any of them "
        "is factoring (C(N)=4N-2(p+q)+1). The reduction chain N -> C(N)/D -> p+q -> "
        "(p,q) has its single hard step at 'compute C(N)/D'. These crystallize the "
        "[ORACLE] equivalence class; they do not remove its one hard step. Correction "
        "adopted: s(a,N) in P does not PROVE no efficient decoder exists -- only that "
        "such a decoder would itself be a poly-time factoring algorithm.")

    report["all_ok"] = bool(
        report["identityA_collision_count"]["ok"] == 120
        and report["identityA_collision_count"]["factor_recovery"] == 120
        and report["identityB_density_theorem"]["ok"] == report["identityB_density_theorem"]["total"]
        and report["identityC_hilo_given_D"]["ok"] == 40
        and all(r["|g(a,N)|^2==N*gcd(a,N)"] and r["C=sum_gcd(a,N) (Pillai)"] == r["C_formula"]
                and abs(r["C_via_gauss"] - r["C_formula"]) < 0.01 for r in gauss_ok)
        and all(r["is_smallest_prime_factor"] for r in anomaly_rows))
    print(json.dumps(report, indent=1))
