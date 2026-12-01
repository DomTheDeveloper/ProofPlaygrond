#!/usr/bin/env python3
"""Checks for siqs.py (self-initializing QS + single large primes).

Correctness only (not a timing benchmark): every returned factor must be a proper
divisor, the self-initialization must produce valid B (B^2 = N mod A) and valid
polynomial roots, the single-large-prime combining must actually fire and its
combined relations must be genuine congruences, and edge inputs must be handled.
"""
from __future__ import annotations

import random
from math import gcd, isqrt

import siqs

FAILS = []


def check(name, cond, extra=""):
    print(("PASS " if cond else "FAIL ") + name + ((" " + extra) if extra else ""))
    if not cond:
        FAILS.append(name)


def _is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in small:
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


def _np(rng, bits):
    while True:
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if _is_prime(x):
            return x


def check_correctness():
    rng = random.Random(2024)
    ok = True
    sizes = [(30, 30), (32, 34), (36, 40), (44, 46), (50, 52), (56, 58)]  # up to ~114-bit
    for pb, qb in sizes:
        p, q = _np(rng, pb), _np(rng, qb)
        N = p * q
        f, st = siqs.siqs(N, seed=3)
        good = f is not None and 1 < f < N and N % f == 0
        ok &= good
        if not good:
            check("siqs factors %d-bit (p=%db q=%db)" % (N.bit_length(), pb, qb), False, "got %s" % f)
    check("siqs factors a spread of balanced semiprimes (60-114 bit)", ok)


def check_self_init():
    # Reconstruct the SIQS inner construction and verify B^2 = N mod A and that the
    # two polynomial roots are genuine roots mod p, for several A's.
    from quadratic_sieve import tonelli_shanks, legendre
    rng = random.Random(5)
    p, q = _np(rng, 34), _np(rng, 36)
    N = p * q
    fb = siqs._factor_base(N, 4000)
    primes = [pp for pp, _ in fb]
    tmem = {pp: s for pp, s in fb}
    B_ok = root_ok = True
    for _ in range(12):
        a_idx = siqs._choose_A_primes(primes, isqrt(2 * N) // 20000, rng)
        if a_idx is None:
            continue
        afacs = [primes[i] for i in a_idx]
        A = 1
        for pp in afacs:
            A *= pp
        Bl = []
        for ql in afacs:
            al = A // ql
            gamma = (tmem[ql] * pow(al % ql, -1, ql)) % ql
            if gamma > ql // 2:
                gamma = ql - gamma
            Bl.append(al * gamma)
        k = len(afacs)
        for mask in range(1 << (k - 1)):
            Bc = Bl[0]
            for l in range(1, k):
                Bc += Bl[l] if (mask >> (l - 1)) & 1 else -Bl[l]
            Bc %= A
            B_ok &= (Bc * Bc - N) % A == 0            # B^2 = N (mod A)
            # roots for a sample prime not dividing A
            for pp in primes[3:8]:
                if A % pp == 0:
                    continue
                sp = tmem[pp]
                ai = pow(A % pp, -1, pp)
                for r in ((ai * (sp - Bc)) % pp, (ai * (-sp - Bc)) % pp):
                    root_ok &= (A * r * r + 2 * Bc * r + (Bc * Bc - N) // A) % pp == 0
    check("self-init: every B satisfies B^2 = N (mod A)", B_ok)
    check("self-init: polynomial roots satisfy A r^2+2B r+C = 0 (mod p)", root_ok)


def check_large_primes():
    # On a size where partials matter, combined relations must appear AND every
    # combined relation must be a genuine congruence (root^2 = product of its
    # recorded prime powers, mod N).
    rng = random.Random(9)
    p, q = _np(rng, 48), _np(rng, 50)
    N = p * q
    f, st = siqs.siqs(N, seed=1)
    check("large primes: combining fires (combined relations > 0)",
          st["relations_combined"] > 0, "comb=%d" % st["relations_combined"])
    check("large primes: factor still correct with combining on",
          f is not None and N % f == 0)

    # Independently verify a batch of combined relations are valid congruences by
    # re-deriving them: re-run collection and audit each stored relation.
    # (White-box: reach into a short run and check congruences.)
    import importlib
    importlib.reload(siqs)
    # monkeypatch _linear_algebra to capture relations
    captured = {}
    orig = siqs._linear_algebra

    def spy(N_, relations, fb_primes, solver=None):
        captured["rel"] = relations
        captured["N"] = N_
        return orig(N_, relations, fb_primes, solver)
    siqs._linear_algebra = spy
    siqs.siqs(N, seed=1)
    siqs._linear_algebra = orig
    rels = captured.get("rel", [])
    cong_ok = True
    tested = 0
    for (root, exps, sign) in rels:
        rhs = (-1) ** 0  # sign handled separately; build product of prime powers
        prod = 1
        for pr, e in exps.items():
            prod = prod * pow(pr, e, captured["N"]) % captured["N"]
        if sign & 1:
            prod = (-prod) % captured["N"]
        if (root * root - prod) % captured["N"] != 0:
            cong_ok = False
            break
        tested += 1
    check("large primes: all relations are genuine congruences root^2 = +-prod (mod N)",
          cong_ok, "(%d audited)" % tested)


def check_edges():
    check("even N -> 2", siqs.siqs(2 * 7919)[0] == 2)
    r = siqs.siqs(1009 ** 2)[0]
    check("perfect square -> root", r == 1009)
    # a prime: SIQS should not fabricate a split (returns None or a trivial miss)
    pr = _np(random.Random(1), 40)
    f, _ = siqs.siqs(pr, seed=1)
    check("prime input: no false split", f is None or f == pr or pr % f == 0)


if __name__ == "__main__":
    check_correctness()
    check_self_init()
    check_large_primes()
    check_edges()
    print("\nTOTAL FAILS:", len(FAILS), FAILS)
    raise SystemExit(1 if FAILS else 0)
