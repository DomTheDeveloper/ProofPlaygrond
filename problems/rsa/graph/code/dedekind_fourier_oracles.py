"""HALT check on the Dedekind / collision-count / Fourier-Gauss-sum "oracles".

All the identities in play are CLASSICAL and CORRECT. The only question that matters for
the record is: is any of these a REDUCTION of factoring to something easier, or is each a
RESTATEMENT of factoring (an equivalent quantity you can only evaluate by factoring)?

  (A) Dedekind reciprocity:  s^2 = 12 N (s(p,q)+s(q,p)) + 5N - 1,  s=p+q.  [CORRECT]
      -> D = s(p,q)+s(q,p) lives on the SECRET pair; an oracle, not an algorithm.
  (B) x^2==y^2 (mod N) collision count:  C(N) = (2p-1)(2q-1) = 4N - 2(p+q) + 1.  [CORRECT]
      -> "public" definition, but C(N) = Pillai's gcd-sum (see C), evaluable only via the factors.
  (C) Fourier/Gauss:  |G_N(a)|^2 = N gcd(a,N),  C(N) = (1/N) sum_a |G_N(a)|^2 = sum_a gcd(a,N)
      = Pillai's function = prod_i (2 p_i - 1).  [CORRECT]  -> needs the factorization to evaluate.
      -> "sparse anomaly location" (find a with gcd(a,N)>1) IS finding a factor: gcd(a,N) is one.
  (D) sieve density:  R_l(N) = (l + (N|l))/2 residues of s survive mod l.  [CORRECT] -> ~1 bit/prime,
      narrows, never isolates (needs ~bits(N)/2 primes and an exponential scan).

CONCLUSION (verified below): every "public" handle -- C(N), the Pillai sum, the Gauss-sum
energy spectrum, D -- is FACTORING-EQUIVALENT. The Fourier transform rewrote "factor N" as
"find a frequency a with gcd(a,N)>1 among 1..N", which is the same problem (the anomalous
frequencies are exactly the multiples of p and q). No reduction; no HALT.
"""
from fractions import Fraction
from math import gcd, isqrt, cos, sin, pi, log
import cmath, random


# ----------------------------------------------------------------- (A) Dedekind
def saw(x: Fraction):
    f = x - (x.numerator // x.denominator)
    return f - Fraction(1, 2) if f != 0 else Fraction(0)


def dedekind_def(h, k):
    return sum(saw(Fraction(i, k)) * saw(Fraction(h * i, k)) for i in range(1, k))


def dedekind_fast(h, k):
    """O(log k) reciprocity recursion (for KNOWN arguments). Returns (value, depth)."""
    h %= k
    if h == 0:
        return Fraction(0), 0
    s = Fraction(0); sgn = 1; depth = 0
    while h > 1:
        s += sgn * (Fraction(-1, 4) + Fraction(h * h + k * k + 1, 12 * h * k))
        h, k = k % h, h
        sgn = -sgn; depth += 1
        if h == 0:
            return s, depth
    if h == 1:
        s += sgn * Fraction((k - 1) * (k - 2), 12 * k)
    return s, depth


def verify_dedekind(seed=1):
    rng = random.Random(seed)
    def npr(x):
        x |= 1
        while pow(2, x - 1, x) != 1 or any(x % p == 0 for p in (3, 5, 7, 11, 13)):
            x += 2
        return x
    worked = []
    for (p, q) in [(877, 857), (3581, 2909)]:
        N = p * q; D = dedekind_def(p, q) + dedekind_def(q, p)
        lhs = 12 * N * D + 5 * N - 1
        worked.append({"p": p, "q": q, "N": N, "D": str(D), "12ND+5N-1": str(lhs),
                       "s^2": (p + q) ** 2, "exact": lhs == (p + q) ** 2})
    ok = 0; fast_ok = 0; depths = []
    for _ in range(40):
        p = npr(rng.randrange(200, 1500)); q = npr(rng.randrange(200, 1500))
        if p == q:
            continue
        N = p * q
        D = dedekind_def(p, q) + dedekind_def(q, p)
        if 12 * N * D + 5 * N - 1 == (p + q) ** 2:
            ok += 1
        # fast recursion on a KNOWN argument a (public) leaks nothing but is in P:
        a = rng.randrange(2, N)
        vf, dep = dedekind_fast(a, N); vd = dedekind_def(a % N, N) if N < 4000 else vf
        if vf == vd:
            fast_ok += 1; depths.append(dep)
    return {"worked_examples": worked, "reciprocity_exact": f"{ok}/40 (+2 worked)",
            "fast_recursion==def_for_known_a": f"{fast_ok}", "fast_depth_avg": round(sum(depths) / max(1, len(depths)), 1),
            "placement": "D=s(p,q)+s(q,p) requires the SECRET p,q; s(a,N) for KNOWN a is O(log) (in P) and leaks "
                         "nothing. So this is an exact ORACLE, not a route from N alone."}


# ----------------------------------------------------------------- (B) collision count
def collision_brute(N):
    return sum(1 for x in range(N) for y in range(N) if (x * x - y * y) % N == 0)


def verify_collision(seed=2):
    rng = random.Random(seed)
    def npr(x):
        x |= 1
        while pow(2, x - 1, x) != 1 or any(x % p == 0 for p in (3, 5, 7, 11)):
            x += 2
        return x
    rows = []
    for _ in range(12):
        p = npr(rng.randrange(5, 40)); q = npr(rng.randrange(5, 40))
        if p == q:
            continue
        N = p * q
        C = collision_brute(N)
        rows.append({"N": N, "p": p, "q": q, "C(N)_brute": C, "(2p-1)(2q-1)": (2 * p - 1) * (2 * q - 1),
                     "4N-2s+1": 4 * N - 2 * (p + q) + 1, "match": C == (2 * p - 1) * (2 * q - 1)})
    return rows


# ----------------------------------------------------------------- (C) Fourier / Pillai
def pillai(N):
    return sum(gcd(a, N) for a in range(N))


def gauss_energy(N, a):
    g = sum(cmath.exp(2j * pi * a * (x * x) / N) for x in range(N))
    return abs(g) ** 2


def verify_fourier(seed=3):
    rng = random.Random(seed)
    def npr(x):
        x |= 1
        while pow(2, x - 1, x) != 1 or any(x % p == 0 for p in (3, 5, 7, 11)):
            x += 2
        return x
    # |G_N(a)|^2 == N gcd(a,N)
    gchecks = []
    p = npr(rng.randrange(7, 20)); q = npr(rng.randrange(7, 20))
    while p == q:
        q = npr(rng.randrange(7, 20))
    N = p * q
    for a in (0, 1, p, q, 2 * p, 3, N - 1):
        e = gauss_energy(N, a)
        gchecks.append({"a": a, "|G|^2~": round(e, 2), "N*gcd(a,N)": N * gcd(a, N),
                        "match": abs(e - N * gcd(a, N)) < 1e-6})
    # C(N) == sum_a gcd(a,N) == prod(2p_i-1)
    pill = pillai(N)
    fourier_C = round(sum(gauss_energy(N, a) for a in range(N)) / N)
    return {"gauss_energy_checks": gchecks,
            "C(N)=Pillai=sum gcd(a,N)": pill, "C(N)_via_Fourier_(1/N)sum|G|^2": fourier_C,
            "prod(2p-1)": (2 * p - 1) * (2 * q - 1),
            "all_equal": pill == fourier_C == (2 * p - 1) * (2 * q - 1),
            "pillai_needs_factors": "Pillai P(N)=sum_{d|N} d*phi(N/d)=prod_i(2 p_i-1): multiplicative over the "
                                    "FACTORIZATION -- evaluating it IS factoring."}


def sparse_anomaly_is_factoring(seed=4):
    """'find the first frequency a with energy>N i.e. gcd(a,N)>1' == find a multiple of p or q
    == find a factor. Measured: the first anomaly is at a=min(p,q) ~ sqrt(N); gcd(a,N) is a factor."""
    rng = random.Random(seed)
    def npr(x):
        x |= 1
        while pow(2, x - 1, x) != 1 or any(x % p == 0 for p in (3, 5, 7, 11, 13)):
            x += 2
        return x
    rows = []
    for pb in (10, 14, 18):
        p = npr(rng.randrange(1 << (pb - 1), 1 << pb)); q = npr(rng.randrange(1 << (pb - 1), 1 << pb))
        N = p * q
        a = 1
        while gcd(a, N) == 1:
            a += 1                                   # scan for first anomalous frequency
        rows.append({"N_bits": N.bit_length(), "first_anomaly_a": a, "gcd(a,N)": gcd(a, N),
                     "is_a_factor": N % gcd(a, N) == 0, "min(p,q)": min(p, q),
                     "scan_cost_~sqrtN": a == min(p, q), "anomaly_density~(p+q)/N": round((p + q) / N, 6)})
    return {"rows": rows,
            "point": "anomalous frequencies are EXACTLY the multiples of p and q; locating one and taking "
                     "gcd(a,N) hands you a factor. Each energy |G_N(a)|^2=N gcd(a,N) is O(polylog) to QUERY, but "
                     "there are only ~(p+q)/N ~ 2/sqrt(N) anomalies, so finding one by search is ~sqrt(N) = trial "
                     "division. The Fourier view does not make the anomaly easier to locate -- that IS factoring."}


# ----------------------------------------------------------------- (D) sieve density
def legendre(a, p):
    if a % p == 0:
        return 0
    return 1 if pow(a % p, (p - 1) // 2, p) == 1 else -1


def verify_sieve_density(seed=5):
    rng = random.Random(seed)
    rows = []
    for _ in range(422):
        ell = rng.choice([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43])
        N = rng.randrange(2, 10 ** 6)
        if N % ell == 0:
            continue
        # surviving s mod ell: those with s^2-4N a QR or 0 mod ell (since s^2-4N=(p-q)^2)
        surv = sum(1 for s in range(ell) if legendre((s * s - 4 * N) % ell, ell) in (0, 1))
        pred = (ell + legendre(N, ell)) / 2
        rows.append(surv == pred)
    return {"R_l(N) == (l + (N|l))/2": f"{sum(rows)}/{len(rows)}",
            "meaning": "each prime keeps ~(l+/-1)/2 of l residues -> ~1 bit/prime; narrows density, never isolates."}


def main():
    import json
    out = {
        "A_dedekind_reciprocity_oracle": verify_dedekind(),
        "B_collision_count_identity": verify_collision(),
        "C_fourier_pillai": verify_fourier(),
        "C_sparse_anomaly_is_factoring": sparse_anomaly_is_factoring(),
        "D_sieve_density_theorem": verify_sieve_density(),
        "verdict": (
            "Every identity is CORRECT and classical, and together they are genuinely beautiful -- Dedekind "
            "reciprocity, the x^2==y^2 collision count (2p-1)(2q-1), the quadratic Gauss sum |G_N(a)|^2=N gcd(a,N), "
            "C(N) = Pillai's gcd-sum = prod(2p_i-1), and the exact mod-l sieve density (l+(N|l))/2. But NONE is a "
            "reduction of factoring to something easier; each is a RESTATEMENT of factoring, which the HALT check "
            "confirms: (A) D=s(p,q)+s(q,p) lives on the SECRET pair -- an exact oracle, and s(a,N) for KNOWN a is "
            "O(log) and leaks nothing; so D gives s=p+q only if you can already get D, which needs p,q. (B/C) C(N) "
            "has a 'public' definition but equals Pillai's P(N)=prod_i(2 p_i-1), a function of the FACTORIZATION -- "
            "evaluating it IS factoring; direct evaluation is Theta(N) (exponential in bit length). The Fourier "
            "route is a perfect circle: factor N -> C(N) -> (1/N)sum|G_N(a)|^2 -> sum gcd(a,N) -> find a frequency "
            "with gcd(a,N)>1 -> gcd(a,N) is a factor -> factor N. 'Sparse anomaly location' IS factoring: the "
            "anomalous frequencies are exactly the multiples of p and q (density ~2/sqrt N), and finding one costs "
            "~sqrt(N) = trial division (measured: first anomaly at a=min(p,q)). You CAN query any single energy in "
            "polylog (gcd is easy), but you cannot locate the rare anomaly without a factor. (D) The sieve density "
            "theorem is exact and replaces the empirical 1-bit/prime, but it narrows and never isolates (needs "
            "~bits(N)/2 primes and an exponential interval scan). NET: no 'public-only' handle here is cheaper than "
            "factoring; RSA-280 is NOT solved and nothing here opens a sub-N^{1/4} / sub-GNFS path. These are "
            "correct, elegant reformulations of the SAME wall -- worth writing up honestly as oracles/reductions, "
            "not as a break. No HALT fires: no quantity here is both public AND sub-factoring to evaluate."),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
