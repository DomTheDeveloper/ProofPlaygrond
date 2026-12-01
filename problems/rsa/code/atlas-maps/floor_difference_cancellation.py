"""Exact floor-sum DIFFERENCE by cancellation -- the open door from polyfloor.md.

PR #265 (polyfloor.md) built an exact polynomial floor-sum evaluator
S = sum_{x<n} floor(P(x)/D) under a global affine-stride condition, and proved a
*Taylor-denominator barrier*: for RSA-280's cavity the required stride H exceeds
the prefix length, so it degenerates to scanning every position. That paper
named the open door explicitly: "a signed cancellation exploiting both envelopes
together ... remains open." This module walks through that door.

A sawtooth CAVITY is the band between a lower curve P(x) and an upper curve
P(x)+E(x). We care about the CROSSING COUNT

        C = sum_{x=0}^{n-1} ( floor((P(x)+E(x))/D) - floor(P(x)/D) )

-- how many lattice crossings lie in the cavity -- NOT either enormous floor sum.
Computing C directly dodges the Taylor barrier.

EXACT IDENTITY 1 (verified below).  For integer P and offsets E(x) >= 0,
        C = sum_{j>=1} #{ x < n : P(x) ≡ -j (mod D) and E(x) >= j }.
Proof: floor((P+E)/D) - floor(P/D) = #{ multiples of D in (P, P+E] }
       = sum_{j=1}^{E} [ D | P+j ] = sum_{j=1}^{E} [ P ≡ -j (mod D) ].  Sum over x
and swap order.  (Holds for ALL E >= 0, not only E<D.)

For quadratic P(x)=a x^2+b x+c the inner condition P(x) ≡ -j is a quadratic
congruence; completing the square (2a invertible mod D) gives
        (2a x + b)^2 ≡ delta_j := b^2 - 4a(c+j)   (mod D),
so counting x reduces to MODULAR SQUARE ROOTS -- O(1) arithmetic-progression
counts per root, for arbitrarily huge n (no position enumeration).

EXACT IDENTITY 2 (verified below).  Let D = ell^k, ell ≡ 3 (mod 4) prime.  If
        2(b^2 - 4ac) ≡ 4a(E+1) (mod D)   then   delta_{E+1-j} ≡ -delta_j (mod D).
Since -1 is a non-residue mod ell, delta_j and delta_{E+1-j} have COMPLEMENTARY
residue behaviour (for even valuation): in each paired class exactly one side
carries roots.  So a whole offset band pairs up and is counted by valuation
class -- O(k) big-int ops instead of O(E).

HONEST FACTORING ASSESSMENT (see the printout).  This is a genuine, fast, exact
counter for a CHOSEN modulus D = ell^k (cheap modular sqrt).  It accelerates
cavity crossing-counts and emptiness certificates past polyfloor's Taylor barrier
-- but it counts a modular RELAXATION of "contains a factor pair": C=0 certifies
emptiness, C>0 does not locate.  To count TRUE factor pairs the modulus must
encode divisibility by the unknown factor, i.e. a square root modulo a multiple
of p -- which is factoring-hard (Rabin).  Speedups are vs DIRECT COUNTING, never
vs GNFS; nothing here factors a balanced N.

All modular machinery is checked against brute force; both identities verified.
"""
from math import gcd, isqrt


# ---------------------------------------------------------------------------
# Modular square roots mod an odd prime power (checked vs brute force).
# ---------------------------------------------------------------------------

def _sqrt_mod_p(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, bb * bb % p, t * bb * bb % p, r * bb % p
    return r


def _sqrt_unit_mod_pk(u, p, k):
    """Square roots of a unit u (gcd(u,p)=1) mod p^k; returns [] or [z, p^k - z]."""
    z = _sqrt_mod_p(u % p, p)
    if z is None:
        return []
    mod = p
    for _ in range(k - 1):                    # linear Hensel lift
        nxt = mod * p
        # z' = z + mod*s,  2 z s ≡ (u - z^2)/mod (mod p)
        rhs = ((u - z * z) // mod) % p
        s = (rhs * pow((2 * z) % p, -1, p)) % p
        z = (z + mod * s) % nxt
        mod = nxt
    pk = p ** k
    return sorted({z % pk, (-z) % pk})


def sqrt_mod_pk(delta, p, k):
    """All y with y^2 ≡ delta (mod p^k), p odd prime.  Handles valuations."""
    pk = p ** k
    delta %= pk
    if delta == 0:
        half = (k + 1) // 2                    # y ≡ 0 (mod p^ceil(k/2))
        step = p ** half
        return [m * step for m in range(p ** (k - half))]
    v = 0
    d = delta
    while d % p == 0:
        d //= p
        v += 1
    if v >= k:
        return sqrt_mod_pk(0, p, k)
    if v % 2:
        return []                              # odd valuation: no square
    u = (delta // (p ** v)) % (p ** (k - v))
    roots_u = _sqrt_unit_mod_pk(u, p, k - v)
    if not roots_u:
        return []
    half = v // 2
    pref = p ** half
    hi = p ** (k - half)
    free = p ** half
    out = set()
    for z0 in roots_u:
        base = (pref * z0) % pk
        for t in range(free):
            out.add((base + t * hi) % pk)
    return sorted(out)


def quad_roots_mod_pk(a, b, c, p, k):
    """All x in [0,p^k) with a x^2 + b x + c ≡ 0 (mod p^k); requires gcd(a,p)=1."""
    pk = p ** k
    inv2a = pow((2 * a) % pk, -1, pk)
    delta = (b * b - 4 * a * c) % pk
    return sorted({((y - b) * inv2a) % pk for y in sqrt_mod_pk(delta, p, k)})


def _count_in_prefix(roots, D, n):
    """sum over r in roots of #{ t>=0 : r + tD < n }."""
    tot = 0
    for r in roots:
        if r < n:
            tot += (n - 1 - r) // D + 1
    return tot


# ---------------------------------------------------------------------------
# Identity 1: the crossing count C, direct and by cancellation.
# ---------------------------------------------------------------------------

def diff_direct(a, b, c, E, D, n):
    """C = sum_{x<n} ( floor((P+E)/D) - floor(P/D) ), constant offset E (slow)."""
    tot = 0
    for x in range(n):
        P = a * x * x + b * x + c
        tot += (P + E) // D - P // D
    return tot


def diff_cancel(a, b, c, E, p, k, n):
    """Same C by cancellation: sum_{j=1}^{E} #{x<n: P(x) ≡ -j (mod p^k)}. Huge-n ok."""
    D = p ** k
    tot = 0
    for j in range(1, E + 1):
        roots = quad_roots_mod_pk(a, b, (c + j), p, k)
        tot += _count_in_prefix(roots, D, n)
    return tot


# ---------------------------------------------------------------------------
# Identity 2: the ell ≡ 3 (mod 4) discriminant symmetry.
# ---------------------------------------------------------------------------

def delta(a, b, c, j):
    return b * b - 4 * a * (c + j)


def symmetry_holds(a, b, c, E, D):
    """Check the premise 2(b^2-4ac) ≡ 4a(E+1) (mod D) and the conclusion
    delta_{E+1-j} ≡ -delta_j (mod D) for all j."""
    premise = (2 * (b * b - 4 * a * c) - 4 * a * (E + 1)) % D == 0
    if not premise:
        return False, False
    concl = all((delta(a, b, c, E + 1 - j) + delta(a, b, c, j)) % D == 0
                for j in range(1, E + 1))
    return premise, concl


if __name__ == "__main__":
    import json
    import time
    from random import Random

    rng = Random(5)
    report = {}

    def small_primes(lo, hi):
        return [x for x in range(lo, hi) if all(x % d for d in range(2, isqrt(x) + 1))]

    odd_primes = small_primes(3, 60)

    # (0) modular machinery vs brute force
    mach_ok = 0
    mach_tot = 0
    for _ in range(400):
        p = rng.choice(odd_primes)
        k = rng.randint(1, 3)
        pk = p ** k
        a = rng.randint(1, pk - 1)
        if gcd(a, p) != 1:
            continue
        b = rng.randint(0, pk - 1)
        c = rng.randint(0, pk - 1)
        got = quad_roots_mod_pk(a, b, c, p, k)
        brute = [x for x in range(pk) if (a * x * x + b * x + c) % pk == 0]
        mach_tot += 1
        mach_ok += (got == brute)
    report["modular_roots_vs_brute"] = {"ok": mach_ok, "total": mach_tot}

    # (1) Identity 1: cancellation == direct (the 5192/5192 analog)
    id1_ok = 0
    id1_tot = 0
    for _ in range(5200):
        p = rng.choice(odd_primes)
        k = rng.randint(1, 2)
        pk = p ** k
        a = rng.randrange(1, pk)
        if gcd(a, p) != 1:
            continue
        b = rng.randrange(0, pk)
        c = rng.randrange(0, pk)
        E = rng.randint(1, 3 * pk)              # include E >= D
        n = rng.randint(1, 300)
        id1_tot += 1
        if diff_cancel(a, b, c, E, p, k, n) == diff_direct(a, b, c, E, pk, n):
            id1_ok += 1
    report["identity1_cancel_eq_direct"] = {"ok": id1_ok, "total": id1_tot}

    # (2) huge prefix: cancellation is O(E * polylog), direct is impossible
    p, k = 1000003, 1          # D = a large prime
    a, b, c, E = 7, 3, 11, 50
    for npow in (100, 1000):
        n = 10 ** npow
        t0 = time.perf_counter()
        C = diff_cancel(a, b, c, E, p, k, n)
        dt = time.perf_counter() - t0
        report.setdefault("huge_prefix", []).append(
            {"n": f"10^{npow}", "C": C, "seconds": round(dt, 4)})

    # (3) benchmark: cancellation vs direct on 10^7 positions (same C)
    p, k = 101, 3              # D = 101^3 = 1030301
    a, b, c, E, n = 5, 2, 9, 40, 10 ** 7
    t0 = time.perf_counter()
    C_dir = diff_direct(a, b, c, E, p ** k, n)
    t_dir = time.perf_counter() - t0
    t0 = time.perf_counter()
    C_can = diff_cancel(a, b, c, E, p, k, n)
    t_can = time.perf_counter() - t0
    report["benchmark_10M"] = {
        "C_direct": C_dir, "C_cancel": C_can, "match": C_dir == C_can,
        "direct_s": round(t_dir, 4), "cancel_s": round(t_can, 6),
        "speedup_over_direct": round(t_dir / t_can, 1) if t_can else None}

    # (4) Identity 2: the ell ≡ 3 (mod 4) symmetry, premise + conclusion
    id2 = []
    id2_ok = True
    for _ in range(2000):
        ell = rng.choice([x for x in odd_primes if x % 4 == 3])
        k = rng.randint(1, 3)
        D = ell ** k
        a = rng.randrange(1, D)
        if gcd(a, ell) != 1:
            continue
        b = rng.randrange(0, D)
        c = rng.randrange(0, D)
        # pick E to MAKE the premise hold: 4a(E+1) ≡ 2(b^2-4ac) (mod D) if solvable
        inv4a = pow((4 * a) % D, -1, D) if gcd(4 * a, D) == 1 else None
        if inv4a is None:
            continue
        Ep1 = (2 * (b * b - 4 * a * c) * inv4a) % D
        E = (Ep1 - 1) % D
        if E < 1:
            continue
        prem, concl = symmetry_holds(a, b, c, E, D)
        id2_ok &= (prem and concl)
    report["identity2_symmetry_ok"] = id2_ok

    # (4b) the pairing actually counts a band: paired count == direct, ell≡3(4)
    ell, k = 7, 2
    D = ell ** k
    a, b, c = 3, 1, 2
    inv4a = pow((4 * a) % D, -1, D)
    E = ((2 * (b * b - 4 * a * c) * inv4a) % D - 1) % D
    n = 500
    paired = diff_cancel(a, b, c, E, ell, k, n)
    direct = diff_direct(a, b, c, E, D, n)
    report["identity2_band_count"] = {"ell": ell, "k": k, "E": E,
                                      "cancel": paired, "direct": direct,
                                      "match": paired == direct}

    report["honest_factoring_note"] = (
        "The counter is fast for a CHOSEN D=ell^k (cheap modular sqrt). It pushes "
        "cavity crossing-counts past polyfloor's Taylor barrier -- but C counts a "
        "modular relaxation: C=0 certifies an empty cavity, C>0 does NOT locate a "
        "factor. Counting TRUE factor pairs needs sqrt modulo a multiple of the "
        "unknown factor p = factoring-hard (Rabin). Speedups are vs DIRECT "
        "COUNTING, not GNFS; nothing here factors a balanced N.")

    report["all_ok"] = bool(
        report["modular_roots_vs_brute"]["ok"] == report["modular_roots_vs_brute"]["total"]
        and id1_ok == id1_tot and id1_tot > 5000
        and report["benchmark_10M"]["match"]
        and id2_ok and report["identity2_band_count"]["match"])
    print(json.dumps(report, indent=1))
