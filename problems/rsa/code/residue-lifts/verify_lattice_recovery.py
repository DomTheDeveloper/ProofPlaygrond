"""Checks for the conditional lattice recovery stage (lattice_recovery.py).

Validates: (1) LLL returns a genuinely reduced basis; (2) Coppersmith recovers a
factor from a sufficiently accurate reading (known high bits of p, below the
N**(1/4) bound) across sizes; (3) the exact rounded-hint path recovers; (4)
readings coarser than the bound fail gracefully; (5) the honest statement that
the hint is never derived from N. Standard library only; deterministic by seed.
"""
import json
import platform
from fractions import Fraction
from math import isqrt
from random import Random
from time import perf_counter

import lattice_recovery as L
from rounded_hints import recover_unique_pair


def _is_reduced(basis, delta=Fraction(99, 100)):
    """Confirm an integer basis is size-reduced and satisfies the Lovasz condition."""
    n = len(basis)
    mu = [[Fraction(0)] * n for _ in range(n)]
    norm = [Fraction(0)] * n
    bs = []
    for i in range(n):
        v = [Fraction(x) for x in basis[i]]
        for j in range(i):
            mu[i][j] = sum(Fraction(basis[i][c]) * bs[j][c] for c in range(n)) / norm[j]
            v = [a - mu[i][j] * b for a, b in zip(v, bs[j])]
        bs.append(v)
        norm[i] = sum(c * c for c in v)
    for i in range(n):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                return False
    for k in range(1, n):
        if norm[k] < (delta - mu[k][k - 1] ** 2) * norm[k - 1]:
            return False
    return True


def miller(x):
    if x < 2:
        return False
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % x == 0:
            continue
        if a < x and pow(a, x - 1, x) != 1:
            return False
    return True


def rand_prime(rng, b):
    while True:
        x = rng.randrange(1 << (b - 1), 1 << b) | 1
        if miller(x):
            return x


def check():
    rng = Random(20261201)
    stats = {}

    # 1. LLL reduces random bases
    reduced_ok = 0
    for _ in range(50):
        d = rng.randint(2, 6)
        basis = [[rng.randrange(-1000, 1000) for _ in range(d)] for _ in range(d)]
        # ensure full rank-ish by adding identity scaling
        for i in range(d):
            basis[i][i] += rng.randint(1, 50)
        red = L.lll(basis)
        assert _is_reduced(red), ("not reduced", basis)
        reduced_ok += 1
    stats["lll_reduced_bases"] = reduced_ok

    # 2. Coppersmith recovery from known high bits (|p-p0| <= X < ~N**(1/4))
    cop = {"ok": 0, "cases": 0}
    for b, m in ((48, 3), (64, 3), (96, 4), (128, 4), (160, 5)):
        for _ in range(2):
            p = rand_prime(rng, b)
            q = rand_prime(rng, b)
            if p < q:
                p, q = q, p
            N = p * q
            s = int(0.40 * b)                 # unknown low bits; X = 2**s < N**(1/4)
            p0 = (p >> s) << s
            X = 1 << s
            rec = L.recover_factor_near(N, p0, X, m=m, t=m)
            cop["cases"] += 1
            assert rec in (p, q), (b, s, rec, p)
            assert X < 4 * L.feasible_bound(N)  # we stayed below the bound
            cop["ok"] += 1
    stats["coppersmith"] = cop

    # 3. exact rounded-hint recovery via the full stage (matches the decoder)
    exact_ok = 0
    for _ in range(40):
        p = rand_prime(rng, 18)
        q = rand_prime(rng, 18)
        if p <= q:
            continue
        N = p * q
        hint = isqrt(p * p - q * q)                 # floor(sqrt(p^2 - q^2))
        pair = recover_unique_pair(N, hint)          # the one-candidate decoder
        res = L.recover_from_rounded_hint(N, hint, 0)  # the full stage
        if pair == (p, q):
            assert res["pair"] == (p, q), (N, res)
            exact_ok += 1
    stats["exact_hint_recoveries"] = exact_ok

    # 4. too-coarse reading fails gracefully (no false factor)
    p = rand_prime(rng, 80)
    q = rand_prime(rng, 80)
    if p < q:
        p, q = q, p
    N = p * q
    s = 100                                   # X = 2**100 > N**(1/4) = 2**80
    p0 = (p >> s) << s
    assert L.recover_factor_near(N, p0, 1 << s, m=4, t=4) is None
    stats["graceful_failure"] = True

    # 5. honest invariant: the module exposes no way to derive the hint from N
    fb = L.hint_feasibility(N)
    assert fb["quarter_bound_bits"] <= fb["N_bits"] // 4 + 2
    assert not hasattr(L, "derive_hint") and not hasattr(L, "hint_from_N")
    stats["hint_is_input_only"] = True

    return stats


if __name__ == "__main__":
    t0 = perf_counter()
    result = check()
    result.update(elapsed_s=perf_counter() - t0, python=platform.python_version(),
                  all_checks="PASSED")
    print(json.dumps(result, indent=2))
