"""Independent correctness checks for the factoring strategies and dispatcher.

Every strategy is validated against brute force or a trusted reference, with an
emphasis on the two invariants that matter: the sieves never drop a genuine
square (soundness), and no strategy ever returns a non-divisor. Runs on the
standard library in a few seconds. Exit code 0 on success.
"""
from itertools import combinations
from math import gcd, isqrt, prod
from random import Random
from time import perf_counter
import json
import platform
import resource

import strategies as S
import generalized as G
from squfof import squfof
from ecm import ecm
from quadratic_sieve import quadratic_sieve
from mpqs import mpqs
from siqs import siqs
from cfrac import cfrac
from power_fiber_search import WIDTH, default_fiber_index


def sieve_primes(limit):
    s = bytearray(b"\x01") * (limit + 1)
    s[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if s[p]:
            s[p * p::p] = bytes((limit - p * p) // p + 1)
    return [i for i, v in enumerate(s) if v]


def reference_factor(n, small_primes):
    """Trial-division factorization; only used on inputs small enough for it."""
    out = []
    for p in small_primes:
        if p * p > n:
            break
        while n % p == 0:
            out.append(p)
            n //= p
    if n > 1:
        out.append(n)
    return sorted(out)


def check():
    rng = Random(20261201)
    stats = {}

    # --- 1. perfect-square predicate vs brute force ---------------------------
    for n in range(0, 20000):
        assert S.is_square(n) == (isqrt(n) ** 2 == n), n
    for _ in range(20000):
        r = rng.randrange(1, 1 << 40)
        assert S.sqrt_if_square(r * r) == r
        assert S.is_square(r * r)
        if r > 1:
            assert not S.is_square(r * r + 1) or isqrt(r * r + 1) ** 2 == r * r + 1
    stats["square_checked"] = 40000

    # --- 2. primality vs a sieve, plus Carmichael and big known cases ---------
    small = sieve_primes(200000)
    prime_set = set(small)
    for n in range(2, 200000):
        assert S.is_probable_prime(n) == (n in prime_set), n
    carmichael = (561, 1105, 1729, 2465, 2821, 6601, 8911, 10585, 15841, 29341,
                  41041, 46657, 52633, 62745, 63973, 75361, 101101, 162401,
                  410041, 1024651, 1152271, 1773289, 62745, 9585921133193329)
    for c in carmichael:
        assert not S.is_probable_prime(c), c
    for p in ((1 << 61) - 1, (1 << 89) - 1, (1 << 107) - 1, 2 ** 127 - 1):
        assert S.is_probable_prime(p), p
    for c in ((1 << 67) - 1, (1 << 64) + 1, 2 ** 128 + 1):
        assert not S.is_probable_prime(c), c
    stats["primality_checked"] = 200000 + len(carmichael) + 7

    # --- 3. perfect power ------------------------------------------------------
    for base in (2, 3, 5, 6, 7, 10, 97, 1000003):
        for exp in range(2, 14):
            pp = S.perfect_power(base ** exp)
            assert pp is not None and pp[0] ** pp[1] == base ** exp and pp[1] >= exp, (base, exp)
    for n in (6, 12, 15, 72, 2 * 3 ** 7, 50, 999983):  # not perfect powers
        assert S.perfect_power(n) is None, n
    stats["power_checked"] = 8 * 12 + 7

    # --- 4. trial division strips exactly the small part ----------------------
    for _ in range(2000):
        n = rng.randrange(2, 1 << 50)
        facs, cof = S.trial_division(n, 1000)
        assert prod(facs) * cof == n
        assert all(f <= 1000 and S.is_probable_prime(f) for f in facs)
        assert all(cof % f for f in sieve_primes(1000))  # cofactor has no factor <=1000
    stats["trial_checked"] = 2000

    # --- 5. Fermat sieve soundness: a genuine square is never screened out -----
    idx = default_fiber_index()
    dropped = 0
    for _ in range(4000):
        n = rng.randrange(3, 1 << 44) | 1
        root = isqrt(n)
        if root * root == n:
            continue
        prepared = idx.prepare(n)
        start = root + 1
        mask = idx.block(prepared, start, WIDTH)
        survivors = {start + j for j in range(WIDTH) if (mask >> j) & 1}
        for a in range(start, start + WIDTH):
            if S.is_square(a * a - n) and a not in survivors:
                dropped += 1
    assert dropped == 0, dropped
    stats["fermat_soundness_positions"] = 4000 * WIDTH

    # --- 6. Fermat finds balanced splits; result is always a true divisor -----
    primes_small = sieve_primes(5000)
    fermat_ok = 0
    for q, p in combinations([x for x in primes_small if x > 1000], 2):
        if p - q > 400:   # close pair -> Fermat territory
            continue
        n = p * q
        f, _ = S.fermat_sieve(n, max_steps=1 << 14)
        assert f is not None and 1 < f < n and n % f == 0, (n, p, q, f)
        fermat_ok += 1
        if fermat_ok >= 1500:
            break
    stats["fermat_balanced_ok"] = fermat_ok

    # --- 7. Lehman: complete in its domain, never wrong anywhere --------------
    lehman_ok = wrong = 0
    for q, p in combinations([x for x in primes_small if x > 100], 2):
        n = p * q
        cbrt = round(n ** (1 / 3))
        f_s, _ = S.lehman(n, sieve_window=1)        # sieve path
        f_d, _ = S.lehman(n, sieve_window=1 << 30)  # direct path
        for f in (f_s, f_d):
            if f is not None and not (1 < f < n and n % f == 0):
                wrong += 1
        if q > cbrt + 1:  # in-domain: must split
            assert f_s and n % f_s == 0 and f_d and n % f_d == 0, (n, p, q)
            lehman_ok += 1
        if lehman_ok >= 2500:
            break
    assert wrong == 0, wrong
    stats["lehman_in_domain_ok"] = lehman_ok

    # --- 8. Pollard rho and p-1 never return a non-divisor; usually succeed ----
    rho_ok = pm1_ok = 0
    for _ in range(400):
        p = S.is_probable_prime
        a = rng.randrange(1 << 10, 1 << 20)
        b = rng.randrange(1 << 20, 1 << 34)
        while not p(a):
            a += 1
        while not p(b):
            b += 1
        n = a * b
        f, _ = S.pollard_rho(n, max_iters=1 << 20)
        if f is not None:
            assert 1 < f < n and n % f == 0, (n, f)
            rho_ok += 1
    # p-1: planted smooth p-1
    base_primes = sieve_primes(100)
    for _ in range(60):
        k = 1
        pm = 2
        while pm.bit_length() < 40:
            pm *= rng.choice(base_primes)
        cand = pm + 1
        while not S.is_probable_prime(cand):
            pm *= 2
            cand = pm + 1
        q = rng.randrange(1 << 20, 1 << 30) | 1
        while not S.is_probable_prime(q):
            q += 2
        n = cand * q
        if n.bit_length() < 40:
            continue
        f, _ = S.pollard_pm1(n, b1=1 << 12, b2=1 << 16)
        if f is not None:
            assert 1 < f < n and n % f == 0, (n, f)
            pm1_ok += 1
    stats["rho_successes"] = rho_ok
    stats["pm1_successes"] = pm1_ok
    assert rho_ok >= 380, rho_ok  # rho should essentially always succeed here

    # --- 9. full dispatcher vs trial-division reference on small composites ----
    ref_primes = sieve_primes(1 << 13)
    disp_checked = 0
    for _ in range(3000):
        n = rng.randrange(2, 1 << 26)
        rep = S.factor(n)
        facs = sorted(int(x) for x in rep["factors"])
        assert prod(facs) == n and rep["verified"] and rep["complete"], (n, facs)
        assert all(S.is_probable_prime(f) for f in facs), (n, facs)
        if n < (1 << 26):
            assert facs == reference_factor(n, ref_primes), (n, facs)
        disp_checked += 1
    stats["dispatcher_vs_reference"] = disp_checked

    # --- 10. dispatcher on planted large structure ----------------------------
    planted = 0
    for _ in range(40):
        bits_s = rng.choice((18, 22, 26))
        bits_b = rng.choice((50, 60, 70))
        s = rng.randrange(1 << bits_s, 1 << (bits_s + 1)) | 1
        while not S.is_probable_prime(s):
            s += 2
        b = rng.randrange(1 << bits_b, 1 << (bits_b + 1)) | 1
        while not S.is_probable_prime(b):
            b += 2
        n = s * b
        rep = S.factor(n)
        facs = sorted(int(x) for x in rep["factors"])
        assert prod(facs) == n and rep["complete"], (n, facs)
        assert facs == sorted((s, b)), (n, facs, s, b)
        planted += 1
    # balanced giants: consecutive primes should fall to Fermat instantly
    for bits in (64, 96, 128, 192, 256):
        base = (1 << (bits // 2)) + rng.randrange(1 << (bits // 2 - 2))
        q = base | 1
        while not S.is_probable_prime(q):
            q += 2
        p = q + 2
        while not S.is_probable_prime(p):
            p += 2
        n = p * q
        rep = S.factor(n)
        assert sorted(int(x) for x in rep["factors"]) == sorted((p, q)), (bits, n)
        planted += 1
    stats["planted_large_ok"] = planted

    # --- 11. SQUFOF: canonical case, battery, and never-wrong -----------------
    assert squfof(11111)[0] in (41, 271)
    squ_ok = squ_wrong = 0
    primes_mid = [x for x in primes_small if x > 1000]
    for _ in range(1500):
        p = rng.choice(primes_mid)
        q = rng.choice(primes_mid)
        if p == q:
            continue
        n = p * q
        if isqrt(n) ** 2 == n:
            continue
        f, _ = squfof(n, max_iters=1 << 20)
        if f is not None:
            if 1 < f < n and n % f == 0:
                squ_ok += 1
            else:
                squ_wrong += 1
    assert squ_wrong == 0, squ_wrong
    assert squ_ok >= 1490, squ_ok  # SQUFOF should split essentially all of these
    stats["squfof_ok"] = squ_ok

    # --- 12. Hart OLF: splits close/rational pairs; never wrong ---------------
    hart_ok = hart_wrong = 0
    for q, p in combinations([x for x in primes_small if x > 500], 2):
        if p - q > 2000:
            continue
        n = p * q
        f, _ = S.hart_olf(n, max_k=1 << 14)
        if f is not None:
            if 1 < f < n and n % f == 0:
                hart_ok += 1
            else:
                hart_wrong += 1
        if hart_ok >= 1200:
            break
    assert hart_wrong == 0, hart_wrong
    stats["hart_ok"] = hart_ok

    # --- 13. General screened-square scan: soundness + Fermat instance --------
    # For random quadratics R(t)=A t^2 + B t + C, the scan must never drop a
    # genuine (t, r) with R(t)=r^2 inside the window (QR screening is sound).
    scan_missed = 0
    for _ in range(300):
        A = rng.choice((1, -1, 2, 3))
        B = rng.randrange(-50, 50)
        C = rng.randrange(-100000, 100000)
        lo = rng.randrange(0, 2000)
        hi = lo + rng.randrange(50, 800)
        found = {(t, r) for t, r in G.screened_square_scan(A, B, C, lo, hi, want="all")}
        for t in range(lo, hi + 1):
            v = A * t * t + B * t + C
            if v >= 0:
                r = isqrt(v)
                if r * r == v and (t, r) not in found:
                    scan_missed += 1
    assert scan_missed == 0, scan_missed
    stats["general_scan_soundness"] = 300
    # Fermat instance agrees with a direct divisor on balanced pairs
    fscan_ok = 0
    for q, p in combinations([x for x in primes_mid], 2):
        if p - q > 300:
            continue
        n = p * q
        g = G.fermat_scan(n, max_steps=1 << 13)
        assert g is not None and 1 < g < n and n % g == 0, (n, p, q, g)
        fscan_ok += 1
        if fscan_ok >= 800:
            break
    stats["fermat_scan_ok"] = fscan_ok

    # --- 14. Euler: two-square reps are valid; factor is a true divisor -------
    euler_ok = euler_wrong = 0
    primes_1mod4 = [x for x in sieve_primes(40000) if x % 4 == 1 and x > 1000]
    for _ in range(200):
        p = rng.choice(primes_1mod4)
        q = rng.choice(primes_1mod4)
        if p == q:
            continue
        n = p * q
        reps = G.two_square_reps(n, max_reps=2)
        for a, b in reps:
            assert a * a + b * b == n, (n, a, b)
        f, _ = G.euler_factor(n)
        if f is not None:
            if 1 < f < n and n % f == 0:
                euler_ok += 1
            else:
                euler_wrong += 1
    assert euler_wrong == 0, euler_wrong
    assert euler_ok >= 180, euler_ok  # two reps exist for p,q = 1 mod 4
    stats["euler_ok"] = euler_ok

    # --- 15. Eisenstein cubic: reps valid; factor is a true divisor -----------
    eis_ok = eis_wrong = 0
    primes_1mod3 = [x for x in sieve_primes(60000) if x % 3 == 1 and x > 1000]
    for _ in range(200):
        p = rng.choice(primes_1mod3)
        q = rng.choice(primes_1mod3)
        if p == q:
            continue
        n = p * q
        for a, b in G.eisenstein_reps(n, max_reps=2):
            assert a * a + a * b + b * b == n, (n, a, b)
        f, _ = G.eisenstein_factor(n)
        if f is not None:
            if 1 < f < n and n % f == 0:
                eis_ok += 1
            else:
                eis_wrong += 1
    assert eis_wrong == 0, eis_wrong
    assert eis_ok >= 180, eis_ok  # two reps exist for p,q = 1 mod 3
    stats["eisenstein_ok"] = eis_ok
    # k-th-power helpers
    assert G.is_kth_power(7 ** 3, 3) == 7 and G.is_kth_power(6 ** 4, 4) == 6
    assert G.is_kth_power(2 ** 10 * 3, 2) is None and G.iroot(10 ** 9, 3) == 1000
    stats["kth_power_checked"] = 1

    # --- 16. ECM: finds medium factors; never returns a non-divisor ----------
    def _rand_prime(bits):
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        while not S.is_probable_prime(x):
            x += 2
        return x

    ecm_ok = ecm_wrong = 0
    for _ in range(12):
        fb = rng.choice((18, 20, 22))
        p = _rand_prime(fb)
        q = _rand_prime(rng.choice((48, 56)))
        if p == q:
            continue
        n = p * q
        f, _ = ecm(n, b1=5000, b2=5000, curves=120, seed=rng.randrange(1 << 20))
        if f is not None:
            if 1 < f < n and n % f == 0:
                ecm_ok += 1
            else:
                ecm_wrong += 1
    assert ecm_wrong == 0, ecm_wrong
    assert ecm_ok >= 10, ecm_ok   # ECM should find these medium factors
    stats["ecm_ok"] = ecm_ok

    # --- 17. Quadratic sieve: factors balanced semiprimes; never wrong -------
    qs_ok = qs_wrong = 0
    for _ in range(3):
        fb = rng.choice((26, 30))         # 52-60 bit balanced; QS fast
        p = _rand_prime(fb)
        q = _rand_prime(fb)
        if p == q:
            continue
        n = p * q
        f, _ = quadratic_sieve(n, seed=rng.randrange(1 << 20))
        if f is not None:
            if 1 < f < n and n % f == 0:
                qs_ok += 1
            else:
                qs_wrong += 1
    assert qs_wrong == 0, qs_wrong
    assert qs_ok >= 2, qs_ok   # QS should split balanced semiprimes
    stats["qs_ok"] = qs_ok

    # --- 18. MPQS: factors balanced semiprimes (incl. past single-poly range) --
    mpqs_ok = mpqs_wrong = 0
    for _ in range(3):
        fb = rng.choice((26, 30))         # 52-60 bit balanced
        p = _rand_prime(fb)
        q = _rand_prime(fb)
        if p == q:
            continue
        n = p * q
        f, _ = mpqs(n, seed=rng.randrange(1 << 20))
        if f is not None:
            if 1 < f < n and n % f == 0:
                mpqs_ok += 1
            else:
                mpqs_wrong += 1
    assert mpqs_wrong == 0, mpqs_wrong
    assert mpqs_ok >= 2, mpqs_ok
    stats["mpqs_ok"] = mpqs_ok

    # --- 19. SIQS: self-init roots verified internally; factors balanced -------
    siqs_ok = siqs_wrong = 0
    for _ in range(3):
        fb = rng.choice((26, 30))         # 52-60 bit balanced
        p = _rand_prime(fb)
        q = _rand_prime(fb)
        if p == q:
            continue
        n = p * q
        f, _ = siqs(n, seed=rng.randrange(1 << 20), selfcheck=True)  # self-checks roots
        if f is not None:
            if 1 < f < n and n % f == 0:
                siqs_ok += 1
            else:
                siqs_wrong += 1
    assert siqs_wrong == 0, siqs_wrong
    assert siqs_ok >= 2, siqs_ok
    stats["siqs_ok"] = siqs_ok

    # --- 19b. SIQS double large prime (large_prime=2) via the union-find graph -
    siqs2_ok = siqs2_comb = 0
    for _ in range(3):
        fb = rng.choice((24, 28))
        p = _rand_prime(fb)
        q = _rand_prime(fb)
        while q == p:
            q = _rand_prime(fb)
        n = p * q
        f, st = siqs(n, seed=rng.randrange(1 << 20), large_prime=2)
        if f is not None and 1 < f < n and n % f == 0:
            siqs2_ok += 1
            siqs2_comb += st.get("relations_combined", 0)
    assert siqs2_ok >= 2, siqs2_ok           # 2LP SIQS still factors
    assert siqs2_comb > 0, siqs2_comb        # and it actually recombines cycles
    stats["siqs_2lp_ok"] = siqs2_ok

    # --- 20. CFRAC: CF identity h_{i-1}^2 = (-1)^i Q_i (mod N), and it factors --
    N = 1000003 * 1000037
    g = isqrt(N)
    P, Q, a = 0, 1, g
    hp2, hp1 = 1, g % N
    for ii in range(1, 40):
        P = a * Q - P
        Q = (N - P * P) // Q
        a = (g + P) // Q
        signed = Q if ii % 2 == 0 else -Q
        assert (hp1 * hp1 - signed) % N == 0, (ii, "CF identity")
        h = (a * hp1 + hp2) % N
        hp2, hp1 = hp1, h
    # End-to-end factoring smoke test at sizes where the pure-Python relation
    # yield is reliable (40-48 bit); the CF identity above is the rigorous part.
    cfrac_ok = cfrac_wrong = 0
    for _ in range(4):
        fb = rng.choice((20, 22, 24))
        p = _rand_prime(fb)
        q = _rand_prime(fb)
        while q == p:
            q = _rand_prime(fb)
        n = p * q
        f, _ = cfrac(n)
        if f is not None:
            if 1 < f < n and n % f == 0:
                cfrac_ok += 1
            else:
                cfrac_wrong += 1
    assert cfrac_wrong == 0, cfrac_wrong
    assert cfrac_ok >= 3, cfrac_ok
    stats["cfrac_identity_steps"] = 39
    stats["cfrac_ok"] = cfrac_ok

    # --- 20b. CFRAC with the DOUBLE large-prime variation (large_prime=2) ------
    lp2_ok = lp2_two = 0
    for _ in range(4):
        fb = rng.choice((20, 22, 24))
        p = _rand_prime(fb)
        q = _rand_prime(fb)
        while q == p:
            q = _rand_prime(fb)
        n = p * q
        f, st = cfrac(n, large_prime=2)
        if f is not None and 1 < f < n and n % f == 0:
            lp2_ok += 1
            lp2_two += st.get("two_lp", 0)
    assert lp2_ok >= 3, lp2_ok               # 2LP must still factor reliably
    assert lp2_two > 0, lp2_two              # and it must actually use 2-prime partials
    stats["cfrac_2lp_ok"] = lp2_ok

    return stats


if __name__ == "__main__":
    t0 = perf_counter()
    result = check()
    result.update(elapsed_s=perf_counter() - t0, python=platform.python_version(),
                  peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                  all_checks="PASSED")
    print(json.dumps(result, indent=2))
