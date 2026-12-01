#!/usr/bin/env python3
"""Checks for siqs.py (self-initializing QS + single large primes + numpy sieve).

Correctness + the unbalanced-input regression that a fragile variant missed. Every
returned factor is a proper divisor; self-init produces valid B (B^2=N mod A) and
valid roots; large-prime combining fires and every relation is a genuine congruence
root^2 = +-prod (mod N); the dispatcher signature (selfcheck, SIQS_MAX_BITS) works.
"""
from __future__ import annotations

import random
from math import gcd, isqrt, prod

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
    for pb, qb in [(30, 30), (32, 34), (36, 40), (30, 44), (44, 46), (50, 52), (56, 58)]:
        p, q = _np(rng, pb), _np(rng, qb)
        N = p * q
        f, st = siqs.siqs(N, seed=3)
        good = f is not None and 1 < f < N and N % f == 0
        ok &= good
        if not good:
            check("siqs factors %d-bit (%d/%d)" % (N.bit_length(), pb, qb), False, "got %s" % f)
    check("siqs factors balanced + unbalanced semiprimes (60-114 bit)", ok)
    # the specific 36/40 regression a fragile SIQS missed
    Nreg = 1079169055687 * 48749104979
    f, _ = siqs.siqs(Nreg, seed=3)
    check("siqs factors the 36/40-bit regression N=1079169055687*48749104979",
          f is not None and Nreg % f == 0)


def check_self_init():
    rng = random.Random(5)
    N = _np(rng, 34) * _np(rng, 36)
    fb = siqs._factor_base(N, 6000)
    primes = [pp for pp, _ in fb]
    tmem = {pp: s for pp, s in fb}
    target_A = max(isqrt(2 * N) // 60000, 3)
    B_ok = root_ok = True
    for _ in range(12):
        a_idx = siqs._choose_A_primes(primes, target_A, rng)
        if a_idx is None:
            continue
        afacs = [primes[i] for i in a_idx]
        A = prod(afacs)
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
            B_ok &= (Bc * Bc - N) % A == 0
            C = (Bc * Bc - N) // A
            for pp in primes[3:8]:
                if A % pp == 0:
                    continue
                ai = pow(A % pp, -1, pp)
                for rr in ((ai * (tmem[pp] - Bc)) % pp, (ai * (-tmem[pp] - Bc)) % pp):
                    root_ok &= (A * rr * rr + 2 * Bc * rr + C) % pp == 0
    check("self-init: every sign-combination B satisfies B^2 = N (mod A)", B_ok)
    check("self-init: polynomial roots satisfy A r^2+2B r+C = 0 (mod p)", root_ok)


def check_large_primes():
    rng = random.Random(9)
    N = _np(rng, 48) * _np(rng, 50)
    captured = {}
    orig = siqs._linear_algebra

    def spy(N_, relations, fb_primes, solver=None):
        captured["rel"], captured["N"] = relations, N_
        return orig(N_, relations, fb_primes, solver)
    siqs._linear_algebra = spy
    f, st = siqs.siqs(N, seed=1)
    siqs._linear_algebra = orig
    check("large primes: combining fires (combined > 0)",
          st.get("relations_combined", 0) > 0, "comb=%d" % st.get("relations_combined", 0))
    check("large primes: factor correct with combining on", f is not None and N % f == 0)
    rels, Nc = captured.get("rel", []), captured.get("N", N)
    cong_ok, tested = True, 0
    for (root, exps, sign) in rels:
        pr = 1
        for pp, e in exps.items():
            pr = pr * pow(pp, e, Nc) % Nc
        if sign & 1:
            pr = (-pr) % Nc
        if (root * root - pr) % Nc != 0:
            cong_ok = False
            break
        tested += 1
    check("large primes: all relations are genuine congruences root^2=+-prod (mod N)",
          cong_ok, "(%d audited)" % tested)
    # large_prime=0 disables combining
    _, s0 = siqs.siqs(_np(random.Random(2), 40) * _np(random.Random(3), 42), seed=1, large_prime=0)
    check("large_prime=0 keeps no combined relations", s0.get("relations_combined", 0) == 0)


def check_dispatcher_compat():
    from siqs import SIQS_MAX_BITS
    check("SIQS_MAX_BITS exported", isinstance(SIQS_MAX_BITS, int) and SIQS_MAX_BITS > 0)
    N = _np(random.Random(7), 40) * _np(random.Random(8), 42)
    check("siqs(n) call", siqs.siqs(N)[0] is not None)
    check("siqs(n, seed=, selfcheck=True) call", siqs.siqs(N, seed=5, selfcheck=True)[0] is not None)
    check("siqs(n, max_polys=) alias accepted", siqs.siqs(N, max_polys=100000, seed=1)[0] is not None)


def check_edges():
    check("even N -> 2", siqs.siqs(2 * 7919)[0] == 2)
    check("perfect square -> root", siqs.siqs(1009 ** 2)[0] == 1009)
    pr = _np(random.Random(1), 40)
    f, _ = siqs.siqs(pr, seed=1)
    check("prime input: no false split", f is None or f == pr or pr % f == 0)


if __name__ == "__main__":
    check_correctness()
    check_self_init()
    check_large_primes()
    check_dispatcher_compat()
    check_edges()
    print("\nTOTAL FAILS:", len(FAILS), FAILS)
    raise SystemExit(1 if FAILS else 0)
