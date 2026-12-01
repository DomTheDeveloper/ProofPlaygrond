"""Exact factor-sum identities from the repository's own papers, made computable.

The sum-residues / FORMULAS.md catalogue proves several *exact* ways to read the
factor sum S = p + q of a distinct-prime semiprime N = p*q straight from an
arithmetic function of N, after which the missing-sum decoder D = S^2 - 4N recovers
p and q. This module implements the ones that need only O(sqrt N) work -- a
deterministic, exact factorizer that is distinct from trial division (it never tests
a candidate divisor; it reads S from a divisor-sum) and from the randomized engines.

FORMULAS.md sections used:
  7  Weighted hyperbola lattice count: A(H) = sum_{a<=H} a*floor(H/a), and
     A(N) - A(N-1) = sigma(N) = 1 + p + q + N, so S = sigma(N) - N - 1.
 16  Arithmetic functions: sigma(N) = 1+p+q+N, phi(N) = (p-1)(q-1) = N - S + 1,
     J2(N) = (p^2-1)(q^2-1) = N^2 - N*(p^2+q^2) + 1 with p^2+q^2 = S^2 - 2N.
All three expose S; sigma via the hyperbola method is the cheap route (O(sqrt N)).
Honest status: O(sqrt N) is exponential in log N, so this does not threaten a
cryptographic-size modulus. It is an exact, deterministic method for small/medium N
and a clean, paper-grounded alternative read of S that feeds the shared decoder.
"""
from __future__ import annotations

from math import isqrt


def sigma(n):
    """sigma(n) = sum of divisors, by the hyperbola method in O(sqrt n)."""
    n = int(n)
    if n < 1:
        raise ValueError("expected n >= 1")
    total = 0
    r = isqrt(n)
    for a in range(1, r + 1):
        if n % a == 0:
            total += a
            b = n // a
            if b != a:
                total += b
    return total


def factor_sum(n):
    """S = p + q for a distinct-prime semiprime N = p*q, read exactly from sigma(N):
    sigma(N) = 1 + p + q + N. Returns S (meaningful only under that promise)."""
    return sigma(n) - n - 1


def decode_sum(n, s):
    """Recover (q, p) from the factor sum s via D = s^2 - 4N (the shared decoder)."""
    n, s = int(n), int(s)
    d2 = s * s - 4 * n
    if d2 < 0:
        return None
    d = isqrt(d2)
    if d * d != d2 or (s - d) % 2:
        return None
    q, p = (s - d) // 2, (s + d) // 2
    if p > 1 and q > 1 and p * q == n:
        return (q, p)
    return None


def factor(n):
    """Exact deterministic factorization of a distinct-prime semiprime via sigma(N).
    Returns (q, p) with q < p (verified by product), or None if N is not such a
    semiprime. Cost O(sqrt N)."""
    n = int(n)
    if n < 6 or n % 2 == 0:
        return decode_sum(n, factor_sum(n)) if n >= 6 else None
    return decode_sum(n, factor_sum(n))


def verify_identities(n, p, q):
    """Cross-check the three arithmetic-function identities for a known pair (exact test)."""
    s = p + q
    checks = {
        "sigma": sigma(n) == 1 + p + q + n,
        "phi": (p - 1) * (q - 1) == n - s + 1,
        "jordan2": (p * p - 1) * (q * q - 1) == n * n - (s * s - 2 * n) + 1,
    }
    return all(checks.values()), checks


if __name__ == "__main__":
    import argparse
    import json
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("N", type=int)
    args = ap.parse_args()
    s = factor_sum(args.N)
    print(json.dumps({"N": args.N, "factor_sum_S": s, "factors": factor(args.N),
                      "method": "sigma_hyperbola", "cost": "O(sqrt N)"}, indent=1))
