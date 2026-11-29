"""Quadratic characters, their rational values at zero, and public input preparation."""
from functools import lru_cache
from fractions import Fraction
from math import isqrt
from sympy import kronecker_symbol


def primes_below(limit):
    flags = bytearray([1])*limit
    if limit < 2:
        return []
    flags[:2] = bytes(2)
    for d in range(2, isqrt(limit-1)+1):
        if flags[d]:
            flags[d*d::d] = bytes((limit-1-d*d)//d+1)
    return [i for i, flag in enumerate(flags) if flag]


def jacobi(a, n):
    if n < 1 or n % 2 == 0:
        raise ValueError("Jacobi denominator must be positive and odd")
    a %= n
    out = 1
    while a:
        twos = (a & -a).bit_length()-1
        a >>= twos
        if twos % 2 and n%8 in (3, 5):
            out = -out
        if a%4 == 3 and n%4 == 3:
            out = -out
        a, n = n % a, a
    return out if n == 1 else 0


def separator(n):
    """Return an odd primitive quadratic character with value -1 on n."""
    if n%4 == 3:
        return -4
    if jacobi(-8,n) == -1:
        return -8
    # Enlarge the sieve only when the first small primes did not suffice.
    last, limit = 2, 64
    while True:
        for ell in primes_below(limit):
            if ell <= last:
                continue
            d = -ell if ell%4 == 3 else -4*ell
            if jacobi(d,n) == -1:
                return d
        last, limit = limit-1, 2*limit


@lru_cache(maxsize=128)
def character_table(d):
    values = tuple(int(kronecker_symbol(d,a)) for a in range(abs(d)))
    assert sum(values)==0
    return values


@lru_cache(maxsize=128)
def at_zero(d):
    """The exact primitive L(0) via the first generalized Bernoulli number."""
    values = character_table(d)
    result = -Fraction(sum(i*v for i,v in enumerate(values)), abs(d))
    if result <= 0:
        raise ArithmeticError("expected a positive primitive L(0)")
    return result


@lru_cache(maxsize=128)
def inert_primes(d, count):
    table = character_table(d)
    limit = max(32, 8*count)
    while True:
        candidates = [p for p in primes_below(limit) if table[p % abs(d)] == -1]
        if len(candidates)>=count:
            return tuple(candidates[:count])
        limit *= 2


def trial_midpoint(n):
    k = (n.bit_length()+1)//2
    return (isqrt(n)+1+(1<<k)-1)//2
