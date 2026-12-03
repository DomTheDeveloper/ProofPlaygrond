"""Verify the 4096-bit certificate using Python 3.9+ and integer arithmetic.

Run: python verify_4096.py [certificate.json]
The default is obstruction_4096.json beside this script.
"""
import json
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prove_prime(n, factors, known_primes):
    """Pocklington's criterion. Each triple is (prime, exponent in F, base).

    For each prime divisor s of n, the two power checks force the full
    prime-power part of n-1 at ell to divide s-1. Thus F divides s-1
    for all such s, and F>sqrt(n) rules out composite n.
    """
    require(n > 2 and n % 2 == 1, "invalid odd prime candidate")
    seen = set()
    F = 1
    for ell, exp, base in factors:
        require(ell in known_primes and ell not in seen and exp >= 1,
                "uncertified or repeated factor")
        seen.add(ell)
        F *= ell**exp
        require((n - 1) % F == 0, "known factor does not divide n-1")
        require(1 < base < n, "invalid Pocklington base")
        require(pow(base, n - 1, n) == 1, "Fermat equality failed")
        require(gcd(pow(base, (n - 1)//ell, n) - 1, n) == 1,
                "Pocklington order witness failed")
    require(F * F > n, "insufficient certified part of n-1")
    known_primes.add(n)


def verify(path):
    data = json.loads(path.read_text())
    require(data["format"] == "norm-one-private-prime-obstruction-v1", "wrong format")
    budget = 2**1000
    primes = {2}
    private = []
    for item in data["private_prime_parameters"]:
        r = item["k"] * 2**985 + 1
        prove_prime(r, [(2, 985, item["base_2"])], primes)
        require(r > budget, "private prime does not exceed the budget")
        private.append(r)
    require(len(private) == len(set(private)) == 4, "need four distinct private primes")

    p, q = int(data["p"]["n"]), int(data["q"]["n"])
    for name, n, r in (("p", p, private[0]), ("q", q, private[2])):
        cert = data[name]
        prove_prime(n, [(2, 26, cert["base_2"]), (r, 1, cert["base_private"])], primes)

    N = p*q
    require(p > q and p.bit_length() == q.bit_length() == 2048 and N.bit_length() == 4096,
            "incorrect ordering or input width")
    require(p < 2*q, "factor ratio exceeds the balanced range")
    require(gcd(N, 3) == 1 and isqrt(N + 1)**2 != N + 1, "public precheck would split")

    # Each private prime exceeds L, hence it is absent from K_L=lcm(1,...,L).
    # A split needs at least one component to die, so a union bound suffices.
    for (ep, rp), (eq, rq) in product(zip((1, -1), private[:2]),
                                       zip((1, -1), private[2:])):
        mp, mq = p - ep, q - eq
        g = gcd(mp, mq)
        require(mp % rp == 0 and (q-1) % rp and (q+1) % rp, "first private divisor failed")
        require(mq % rq == 0 and (p-1) % rq and (p+1) % rq, "second private divisor failed")
        require((mp//g) % rp == 0 and (mq//g) % rq == 0, "private divisor was cancelled")
        require((rp + rq) * 2**999 < rp*rq, "uniform-probe bound failed")

        # Count early proper gcds as successes; both-nonunit draws are retried.
        up, uq = (p-1)*mp, (q-1)*mq
        units = up*uq
        early = up*(q*q-uq) + uq*(p*p-up)
        numerator = early*rp*rq + units*(rp+rq)
        denominator = (early + units)*rp*rq
        require(numerator * 2**999 < denominator, "counted-attempt bound failed")

    print("Pocklington verified 4 private primes and both 2048-bit factors.")
    print("4096-bit product, factor ratio < 2, gcd(3,N)=1, N+1 nonsquare.")
    print("All 4 sign pairs: uniform and counted success < 2^-999 for L <= 2^1000.")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit(__doc__)
    default = Path(__file__).with_name("obstruction_4096.json")
    verify(Path(sys.argv[1]) if len(sys.argv) == 2 else default)
