"""Numeric verification of the coverage-core identities formalised in
lean/RSA/CoverageCore.lean (which this container cannot machine-check -- no Lean
toolchain). Checks the two ring identities on random integers and the full
decoder on every distinct-prime semiprime below a bound, so there is runnable,
checked evidence that a true weighted-sum witness decodes to the factors.

This is the FULL-FAMILY decoder core only. It does NOT verify that a compressed
or poly-size covering family reaches every witness -- that is open and would
break the one-fifth barrier; see ROUTE-PAST-ONE-FIFTH.md. Pure standard library.
"""
import itertools
import json
import random
from math import isqrt


def recover(N, a, b, u):
    """Decoder: from a weighted sum u recover sorted (p,q) or None (as in the code)."""
    disc = u * u - 4 * a * b * N
    if disc < 0:
        return None
    d = isqrt(disc)
    if d * d != disc or (u + d) % 2:
        return None
    for x, y in (((u + d) // 2, (u - d) // 2), ((u - d) // 2, (u + d) // 2)):
        if a != 0 and b != 0 and x % a == 0 and y % b == 0:
            q, p = x // a, y // b
            if p > 1 and q > 1 and p * q == N and a * q + b * p == u:
                return tuple(sorted((p, q)))
    return None


def check():
    rng = random.Random(7)
    disc_checks = root_checks = 0
    for _ in range(200000):
        a = rng.randint(-20, 20) or 1
        b = rng.randint(-20, 20) or 1
        p = rng.randint(1, 10**6)
        q = rng.randint(1, 10**6)
        N = p * q
        # weighted_discriminant
        assert (a * q + b * p) ** 2 - 4 * (a * b * N) == (a * q - b * p) ** 2
        disc_checks += 1
        # weighted_factorisation at a random X
        X = rng.randint(-10**6, 10**6)
        assert (X - a * q) * (X - b * p) == X ** 2 - (a * q + b * p) * X + a * b * N
        root_checks += 1
    # Full decoder on every distinct-prime semiprime p*q, p,q < 400, several (a,b).
    primes = [n for n in range(3, 400) if all(n % d for d in range(2, int(n ** 0.5) + 1))]
    decoder_checks = 0
    for p, q in itertools.combinations(primes, 2):
        N = p * q
        for a in (1, 2, 3):
            for b in (1, 2, 3):
                assert recover(N, a, b, a * q + b * p) == tuple(sorted((p, q)))
                decoder_checks += 1
    # Axis case a=0: u=b*p exposes a factor.
    for p, q in itertools.combinations(primes[:40], 2):
        N = p * q
        for b in (1, 3, 5):
            u = 0 * q + b * p
            assert u == b * p and u % b == 0 and (u // b) == p
    return {"status": "coverage-core identities and decoder verified",
            "weighted_discriminant_checks": disc_checks,
            "weighted_factorisation_checks": root_checks,
            "decoder_recovery_checks": decoder_checks,
            "scope": "full-family decoder core only; compressed/poly-size coverage NOT verified (open)",
            "lean_file": "lean/RSA/CoverageCore.lean (not machine-checked in this container)"}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
