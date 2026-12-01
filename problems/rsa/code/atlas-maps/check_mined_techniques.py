#!/usr/bin/env python3
"""Checks for the paper/Lean-mined deterministic factoring modules.

Covers the three methods inferred from the repository's own write-ups and Lean
developments and added to the Python solver:

  exact_sum.py        -- sigma-hyperbola factor-sum identities (FORMULAS.md 7, 16)
  dyadic_midpoint.py  -- 2-adic square-root-class midpoint (factor-midpoint-search)
  coppersmith.py      -- known-high-bits univariate Coppersmith (factor-ratio-bounds)

Every assertion is an exact arithmetic fact (no tolerance, no "looks factored"):
divisor sums are cross-checked against brute force, 2-adic roots against a full
residue scan, every reported split against p*q == N, the LLL output against the
lattice determinant invariant, and Coppersmith recovery against the planted prime.
"""
from __future__ import annotations

import random
from math import isqrt, prod

import exact_sum
import dyadic_midpoint
import coppersmith
from factor_portfolio import is_probable_prime, factor_integer

FAILS = []


def check(name, cond, detail=""):
    print(("PASS " if cond else "FAIL ") + name + (" " + detail if detail else ""))
    if not cond:
        FAILS.append(name)


def _rand_prime(rng, bits):
    while True:
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if is_probable_prime(x):
            return x


def _sigma_bruteforce(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


# --------------------------------------------------------------------------- #
# exact_sum: the divisor-sum identities
# --------------------------------------------------------------------------- #
def check_exact_sum():
    ok = all(exact_sum.sigma(n) == _sigma_bruteforce(n) for n in range(1, 2001))
    check("exact_sum.sigma matches brute force (n=1..2000)", ok)

    rng = random.Random(11)
    sum_ok = decode_ok = id_ok = factor_ok = True
    trials = 0
    for _ in range(40):
        p = _rand_prime(rng, rng.choice((10, 12, 14)))
        q = _rand_prime(rng, rng.choice((10, 12, 14)))
        if p == q:
            continue
        trials += 1
        n = p * q
        lo, hi = sorted((p, q))
        sum_ok &= exact_sum.factor_sum(n) == p + q
        decode_ok &= exact_sum.decode_sum(n, p + q) == (lo, hi)
        id_ok &= exact_sum.verify_identities(n, p, q)[0]
        factor_ok &= exact_sum.factor(n) == (lo, hi)
    check("exact_sum.factor_sum reads S = p+q exactly", sum_ok, "(%d semiprimes)" % trials)
    check("exact_sum.decode_sum inverts S -> (p,q)", decode_ok)
    check("exact_sum identities sigma/phi/J2 all hold", id_ok)
    check("exact_sum.factor returns the verified pair", factor_ok)

    # even semiprime 2*q is still a distinct-prime semiprime and must factor.
    q = _rand_prime(random.Random(5), 16)
    check("exact_sum.factor handles the even prime factor", exact_sum.factor(2 * q) == (2, q))
    # a prime is not a distinct-prime semiprime: must abstain (no false split).
    check("exact_sum.factor abstains on a prime", exact_sum.factor(_rand_prime(random.Random(6), 20)) is None)


# --------------------------------------------------------------------------- #
# dyadic_midpoint: 2-adic square-root classes + the midpoint search
# --------------------------------------------------------------------------- #
def check_dyadic_midpoint():
    # sqrt_mod_2k returns EXACTLY the set of square roots of n modulo 2^k.
    roots_ok = True
    for k in range(0, 11):
        mod = 1 << k
        for n in range(1, mod, 2):           # odd residues only
            want = {x for x in range(mod) if (x * x - n) % mod == 0}
            got = set(dyadic_midpoint.sqrt_mod_2k(n, k))
            # every returned root is valid, and all valid roots are returned
            if any((r * r - n) % mod != 0 for r in got) or got != want:
                roots_ok = False
                break
        if not roots_ok:
            break
    check("dyadic sqrt_mod_2k enumerates all 2-adic roots (k<=10)", roots_ok)

    # The Lean worked examples (factor-midpoint-search).
    check("dyadic factors 703697 -> (503,1399)", dyadic_midpoint.dyadic_midpoint_factor(703697) == (503, 1399))
    check("dyadic factors 1062319 -> (521,2039)", dyadic_midpoint.dyadic_midpoint_factor(1062319) == (521, 2039))

    # Constructed small-odd-part half-gaps: d = 2^t * u with small u must be caught.
    rng = random.Random(23)
    caught = 0
    constructed = 0
    for _ in range(60):
        p = _rand_prime(rng, rng.choice((14, 16, 18)))
        t = rng.choice((4, 6, 8, 10))
        u = rng.choice((1, 3, 5, 7))
        q = p + (1 << (t + 1)) * u          # half-gap d=(q-p)/2 = 2^t*u, odd part u
        if not is_probable_prime(q) or p == q:
            continue
        constructed += 1
        res = dyadic_midpoint.dyadic_midpoint_factor(p * q, rounds=48, blocks=512)
        if res == tuple(sorted((p, q))):
            caught += 1
    check("dyadic catches small-odd-part gaps d=2^t*u", caught == constructed,
          "(%d/%d)" % (caught, constructed))

    # Correctness-when-found on generic odd semiprimes (it may abstain -- that is fine;
    # but it must never return a wrong split).
    never_wrong = True
    for _ in range(80):
        p = _rand_prime(rng, 16)
        q = _rand_prime(rng, 16)
        if p == q:
            continue
        n = p * q
        res = dyadic_midpoint.dyadic_midpoint_factor(n, rounds=24, blocks=128)
        if res is not None and (len(res) != 2 or prod(res) != n):
            never_wrong = False
            break
    check("dyadic never returns an invalid split (generic odd semiprimes)", never_wrong)

    # Clean abstention / handling of degenerate inputs.
    check("dyadic abstains on a prime", dyadic_midpoint.dyadic_midpoint_factor(_rand_prime(random.Random(9), 20)) is None)
    check("dyadic splits an even number", dyadic_midpoint.dyadic_midpoint_factor(2 * 7919) == (2, 7919))

    # It is wired into the portfolio pipeline and reported honestly.
    out = factor_integer(703697)
    check("portfolio routes 703697 through the dyadic stage",
          out["factors"] == (503, 1399) and out["method"] == "dyadic_midpoint")


# --------------------------------------------------------------------------- #
# coppersmith: LLL invariant + known-high-bits recovery
# --------------------------------------------------------------------------- #
def _gram_det(rows):
    # |det of the lattice| via the integer Gram matrix determinant (Bareiss-free:
    # these are small dims, use fraction-free expansion through nested lists).
    import itertools
    m = len(rows)
    # Build Gram = B B^T, then compute its determinant exactly (integer matrix).
    G = [[sum(a * b for a, b in zip(rows[i], rows[j])) for j in range(m)] for i in range(m)]

    def det(M):
        n = len(M)
        if n == 1:
            return M[0][0]
        total = 0
        for c in range(n):
            minor = [row[:c] + row[c + 1:] for row in M[1:]]
            total += ((-1) ** c) * M[0][c] * det(minor)
        return total
    return det(G)


def check_coppersmith():
    # LLL yields a basis of the SAME lattice: the Gram determinant is invariant.
    rng = random.Random(31)
    det_ok = short_ok = True
    for _ in range(20):
        dim = rng.choice((2, 3, 4))
        basis = [[rng.randrange(-20, 21) for _ in range(dim)] for _ in range(dim)]
        if _gram_det(basis) == 0:            # skip degenerate (not a full lattice)
            continue
        red = coppersmith.lll(basis)
        det_ok &= _gram_det(basis) == _gram_det(red)
        in_norm = min(sum(v * v for v in r) for r in basis if any(r))
        out_norm = min(sum(v * v for v in r) for r in red if any(r))
        short_ok &= out_norm <= in_norm     # reduced basis has a no-longer shortest vector
    check("coppersmith.lll preserves the lattice (Gram det invariant)", det_ok)
    check("coppersmith.lll does not lengthen the shortest vector", short_ok)

    # Known-high-bits recovery: plant a balanced semiprime, zero the low bits of p,
    # and recover p from the top bits alone. Deterministic given the prefix.
    rng = random.Random(7)
    recovered = 0
    cases = [(24, 6, 3, 2), (28, 7, 3, 2), (32, 8, 3, 2), (32, 10, 4, 2)]
    for pbits, unknown, m, t in cases:
        p = _rand_prime(rng, pbits)
        q = _rand_prime(rng, pbits)
        n = p * q
        approx = (p >> unknown) << unknown
        got = coppersmith.coppersmith_high_bits(n, approx, 1 << unknown, m=m, t=t)
        if got in (p, q):
            recovered += 1
    check("coppersmith recovers p from known high bits", recovered == len(cases),
          "(%d/%d)" % (recovered, len(cases)))

    # The convenience wrapper agrees.
    p = _rand_prime(random.Random(99), 28)
    q = _rand_prime(random.Random(100), 28)
    n = p * q
    high = (p >> 8) << 8
    check("coppersmith.factor_known_high_bits wrapper recovers a factor",
          coppersmith.factor_known_high_bits(n, high, 8) in (p, q))


if __name__ == "__main__":
    check_exact_sum()
    check_dyadic_midpoint()
    check_coppersmith()
    print("\nTOTAL FAILS:", len(FAILS), FAILS)
    raise SystemExit(1 if FAILS else 0)
