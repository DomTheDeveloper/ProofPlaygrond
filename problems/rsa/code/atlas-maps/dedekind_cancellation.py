"""Exact sawtooth cancellation: Dedekind reciprocity pins the factor sum p+q.

The sawtooth ((x)) = x - floor(x) - 1/2 (0 at integers) is the heart of the
repository's sawtooth program. Its order-k bilinear sum is the DEDEKIND SUM

        s(h,k) = sum_{i=1}^{k-1} ((i/k)) ((h i / k)) ,

a sum of k-1 sawtooth products with no closed form. But Dedekind RECIPROCITY
makes the pair collapse -- an exact nonlinear floor-sum cancellation:

        s(h,k) + s(k,h) = -1/4 + (1/12)(h/k + k/h + 1/(hk))        (gcd(h,k)=1).

For a semiprime N = p q with s = p+q (p>q odd primes), substitute h=p, k=q and
p^2+q^2 = s^2 - 2N:

        s(p,q) + s(q,p) = -1/4 + (s^2 - 2N + 1)/(12 N)
   <=>  s^2 = 12 N ( s(p,q) + s(q,p) ) + 5 N - 1.                   (*)

Two sawtooth sums of lengths q-1 and p-1 -- order p+q terms -- cancel to a
rational fixed by N and s alone. (*) is EXACT (verified below to the last bit).

Factoring consequence, stated honestly. Knowing D := s(p,q)+s(q,p) gives
s = isqrt(12 N D + 5 N - 1), then p,q = (s +- sqrt(s^2-4N))/2. So D is an EXACT
factoring oracle -- it joins the repository's [ORACLE] equivalence class
(sigma(N), p+q, h(-4N), the hilo comparator, ...). The catch is the same one that
class always carries: evaluating D needs the secret pair (p,q). The Dedekind sum
s(a,N) with a KNOWN first argument is computable in O(log N) by the same
reciprocity recursion (no factoring) -- so, being in P, it cannot leak the
factorization; the oracle is specifically s(secret, secret). This is the exact
cancellation, and exactly why it does not break anything.

Verified in __main__: fast recursion == definition; identity (*) exact on
semiprimes; end-to-end oracle factoring given the (secret) factors; and s(a,N)
computed factoring-free in O(log N).
"""
from fractions import Fraction
from math import gcd, isqrt


# ---------------------------------------------------------------------------
# Dedekind sum: by definition, and by the O(log k) reciprocity recursion.
# ---------------------------------------------------------------------------

def sawtooth(x):
    """((x)) = x - floor(x) - 1/2, and 0 at integers.  x a Fraction."""
    if x.denominator == 1:
        return Fraction(0)
    return x - (x.numerator // x.denominator) - Fraction(1, 2)


def dedekind_def(h, k):
    """s(h,k) straight from the definition (O(k)); exact Fraction."""
    h %= k
    total = Fraction(0)
    for i in range(1, k):
        total += sawtooth(Fraction(i, k)) * sawtooth(Fraction(h * i, k))
    return total


def dedekind_fast(h, k):
    """s(h,k) by the reciprocity/Euclid recursion (O(log k)); exact Fraction."""
    if gcd(h, k) != 1:
        raise ValueError("Dedekind sum needs gcd(h,k)=1")
    h %= k
    if h == 0:
        return Fraction(0)
    if h == 1:
        return Fraction((k - 1) * (k - 2), 12 * k)          # closed form s(1,k)
    # s(h,k) = -1/4 + (h/k + k/h + 1/(hk))/12 - s(k mod h, h)
    return (Fraction(-1, 4)
            + (Fraction(h, k) + Fraction(k, h) + Fraction(1, h * k)) / 12
            - dedekind_fast(k % h, h))


# ---------------------------------------------------------------------------
# The exact cancellation identity and its factoring oracle.
# ---------------------------------------------------------------------------

def reciprocity_rhs(h, k):
    """-1/4 + (1/12)(h/k + k/h + 1/(hk)); the closed form the two sums collapse to."""
    return Fraction(-1, 4) + (Fraction(h, k) + Fraction(k, h) + Fraction(1, h * k)) / 12


def factor_sum_from_dedekind(N, D):
    """Given D = s(p,q)+s(q,p) exactly, recover s=p+q via (*):  s^2 = 12 N D +5N -1."""
    val = 12 * N * D + 5 * N - 1              # equals s^2 exactly (a Fraction, integer-valued)
    if val.denominator != 1:
        return None
    s2 = int(val)
    s = isqrt(s2)
    return s if s * s == s2 else None


def factor_via_cancellation(p, q):
    """End-to-end: compute D from the (secret) factors, recover s, split N. Exact."""
    N = p * q
    D = dedekind_fast(p, q) + dedekind_fast(q, p)
    s = factor_sum_from_dedekind(N, D)
    if s is None:
        return None
    disc = s * s - 4 * N
    r = isqrt(disc)
    if r * r != disc:
        return None
    return ((s + r) // 2, (s - r) // 2, D)


# ---------------------------------------------------------------------------
# Honest barrier: s(a,N) with KNOWN a is O(log N) -- in P, no factoring, no leak.
# ---------------------------------------------------------------------------

def dedekind_steps(h, k):
    """s(h,k) with a step counter (the Euclid depth ~ O(log k))."""
    steps = [0]

    def rec(h, k):
        steps[0] += 1
        h %= k
        if h == 0:
            return Fraction(0)
        if h == 1:
            return Fraction((k - 1) * (k - 2), 12 * k)
        return (Fraction(-1, 4)
                + (Fraction(h, k) + Fraction(k, h) + Fraction(1, h * k)) / 12
                - rec(k % h, h))

    val = rec(h, k)
    return val, steps[0]


def qr_sieve_density(N, primes, trials, rng):
    """KEEP GOING -- modular lift / crossing count.  The true s=p+q has
    s^2-4N=(p-q)^2 a perfect square, hence a QR mod every prime.  A random s'
    passes 's'^2-4N is a QR mod ell' with prob ~1/2 per prime, so each small
    prime gives ~1 bit.  Sample random even s' across a WIDE range (no window
    artifact) and return the surviving fraction."""
    base = 2 * isqrt(N)
    span = 1 << 48                      # wide range so the true s is not special here
    live = 0
    for _ in range(trials):
        sp = base + 2 * rng.randrange(span)
        disc = sp * sp - 4 * N
        ok = True
        for ell in primes:
            if N % ell == 0:
                continue
            if pow(disc % ell, (ell - 1) // 2, ell) == ell - 1:   # non-residue
                ok = False
                break
        live += ok
    return live / trials


if __name__ == "__main__":
    import json
    from random import Random
    from math import log2

    rng = Random(3)
    report = {}

    def rp(bits):
        from cfrac import _is_prime
        while True:
            n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if _is_prime(n):
                return n

    # (1) fast recursion == definition (exact) on random coprime pairs
    agree = 0
    for _ in range(300):
        k = rng.randint(2, 200)
        h = rng.randint(1, k - 1)
        if gcd(h, k) != 1:
            continue
        if dedekind_fast(h, k) == dedekind_def(h, k):
            agree += 1
        else:
            report.setdefault("recursion_mismatch", []).append((h, k))
    report["fast_eq_def_checks"] = agree
    report["fast_eq_def_ok"] = "recursion_mismatch" not in report

    # (2) the exact cancellation identity (*) on semiprimes, to the last bit
    ex = []
    ident_ok = True
    for bits in (8, 10, 12, 14, 16):
        p, q = rp(bits), rp(bits)
        while q == p:
            q = rp(bits)
        if q > p:
            p, q = q, p
        N, s = p * q, p + q
        D = dedekind_fast(p, q) + dedekind_fast(q, p)
        rhs = reciprocity_rhs(p, q)
        lhs_closed = Fraction(-1, 4) + Fraction(s * s - 2 * N + 1, 12 * N)
        s2 = 12 * N * D + 5 * N - 1
        ok = (D == rhs == lhs_closed) and s2.denominator == 1 and int(s2) == s * s
        ident_ok &= ok
        if len(ex) < 4:
            ex.append({"p": p, "q": q, "N": N, "s": s,
                       "D=s(p,q)+s(q,p)": str(D),
                       "12N*D+5N-1": int(s2), "s^2": s * s, "exact": ok})
    report["cancellation_identity_examples"] = ex
    report["cancellation_identity_ok"] = ident_ok

    # (3) end-to-end oracle: D -> s -> factors (given the secret p,q), exact
    fac_ok = 0
    for _ in range(12):
        p, q = rp(14), rp(14)
        while q == p:
            q = rp(14)
        res = factor_via_cancellation(p, q)
        if res and {res[0], res[1]} == {p, q}:
            fac_ok += 1
    report["oracle_factoring"] = {"ok": fac_ok, "total": 12}

    # (4) honest barrier: s(a,N) with KNOWN a is O(log N) (in P) -- cannot leak.
    steps_rows = []
    for bits in (32, 64, 128, 256, 512):
        p, q = rp(bits // 2), rp(bits // 2)
        N = p * q
        a = 2 + rng.randrange(1 << 20)
        while gcd(a, N) != 1:
            a += 1
        _, st = dedekind_steps(a, N)
        steps_rows.append({"N_bits": N.bit_length(), "euclid_steps": st,
                           "~c*log2(N)": round(st / log2(N), 2)})
    report["s(a,N)_is_polylog"] = {
        "rows": steps_rows,
        "note": ("s(a,N) with known a needs no factoring (Euclid depth ~ log N); "
                 "being in P it cannot reveal p+q. The oracle (*) requires "
                 "s(p,q)+s(q,p) -- the SECRET pair. Hence [ORACLE] class, not a crack.")}

    # (5) KEEP GOING: modular lift / crossing count -- free bits of s = p+q
    from cfrac import _is_prime
    p, q = rp(26), rp(26)
    while q == p:
        q = rp(26)
    Nbig = p * q
    allp = [x for x in range(3, 200) if _is_prime(x)]
    sieve_rows = []
    for k in (0, 2, 4, 6, 8, 10, 12):
        dens = qr_sieve_density(Nbig, allp[:k], trials=20000, rng=rng)
        sieve_rows.append({"primes_used": k, "surviving_density": round(dens, 5),
                           "bits_gained=-log2(density)": round(-log2(dens), 2) if dens else None})
    report["modular_lift_qr_sieve"] = {
        "rows": sieve_rows,
        "finding": ("Each small prime gives ~1 bit (density ~ halves): bits_gained "
                    "grows ~linearly in #primes. The true s always survives "
                    "(s^2-4N is a perfect square, a QR mod every prime). But free "
                    "info ~ #primes bits, while ISOLATING s needs ~bits(N)/2 bits, "
                    "and realizing them means scanning the exponential a-interval "
                    "(the sieve modulus prod(ell) outruns the range). So the "
                    "crossing/modular lever narrows density, never isolates "
                    "cheaply: the same wall, quantified -- not a crack.")}

    report["all_ok"] = bool(report["fast_eq_def_ok"] and report["cancellation_identity_ok"]
                            and report["oracle_factoring"]["ok"] == 12)
    print(json.dumps(report, indent=1))
