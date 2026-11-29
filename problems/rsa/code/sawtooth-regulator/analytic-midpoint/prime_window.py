"""Belabas--Friedman, Theorem 1, specialized to a real quadratic field.

The caller supplies a squarefree d = 3 mod 4. No factorization is needed.
Prime weights are enclosed before summing them with exact integer arithmetic.
"""

from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from functools import lru_cache
from math import isqrt
from typing import NamedTuple


down = Context(prec=44, rounding=ROUND_FLOOR)
up = Context(prec=44, rounding=ROUND_CEILING)
nearest = Context(prec=44)
SCALE = 1 << 80


class Bound(NamedTuple):
    lo: Decimal
    hi: Decimal

    def __add__(self, other):
        other = bound(other)
        return Bound(down.add(self.lo, other.lo), up.add(self.hi, other.hi))

    def __sub__(self, other):
        other = bound(other)
        return Bound(down.subtract(self.lo, other.hi), up.subtract(self.hi, other.lo))

    def __mul__(self, other):
        other = bound(other)
        ends = [(x, y) for x in self for y in other]
        return Bound(min(down.multiply(x, y) for x, y in ends),
                     max(up.multiply(x, y) for x, y in ends))

    def __truediv__(self, other):
        other = bound(other)
        if other.lo <= 0:
            raise ValueError("positive denominator required")
        ends = [(x, y) for x in self for y in other]
        return Bound(min(down.divide(x, y) for x, y in ends),
                     max(up.divide(x, y) for x, y in ends))

    def monotone(self, function):
        # Decimal ln, exp and sqrt are correctly rounded to nearest.
        return Bound(nearest.next_minus(function(self.lo)),
                     nearest.next_plus(function(self.hi)))

    def log(self):
        return self.monotone(nearest.ln)

    def sqrt(self):
        return self.monotone(nearest.sqrt)

    def exp(self):
        return self.monotone(nearest.exp)


def bound(x):
    if isinstance(x, Bound):
        return x
    return Bound(Decimal(x), Decimal(x))


def primes_below(x):
    sieve = bytearray(b"\x01") * x
    for i in range(2, isqrt(x - 1) + 1):
        if sieve[i]:
            sieve[i*i:x:i] = bytes(len(range(i*i, x, i)))
    return (i for i in range(3, x, 2) if sieve[i])


@lru_cache(maxsize=1)
def prime_weights(x):
    if x < 69:
        raise ValueError("Theorem 1 needs X >= 69")
    logx, log3x = bound(x).log(), bound(3*x).log()
    coefficient = bound(3) / (log3x * 2)
    weights = []
    for p in primes_below(x):
        odd_lo = odd_hi = even_lo = even_hi = 0
        power, a = p, 1
        while power < x:
            if 9*power <= x:
                w = bound(1) / (a*power)
            else:
                ratio = (bound(power) / x).sqrt()
                w = coefficient * (logx - ratio * bound(power).log()) / (a*power)
            fixed = w * SCALE
            lo = int(fixed.lo.to_integral_value(rounding=ROUND_FLOOR))
            hi = int(fixed.hi.to_integral_value(rounding=ROUND_CEILING))
            if a % 2:
                odd_lo += lo
                odd_hi += hi
            else:
                even_lo += lo
                even_hi += hi
            a += 1
            power *= p
        weights.append((p, odd_lo, odd_hi, even_lo, even_hi))
    return weights


def error_bound(discriminant, x):
    """Upper endpoint of the published degree-two error."""
    logd = bound(discriminant).log()
    rootx = bound(x).sqrt()
    prefactor = bound("2.324") * logd / (rootx * bound(3*x).log())
    correction = bound(1) + bound("3.88") / (bound(x)/9).log()
    dilation = bound(1) + bound(2) / logd.sqrt()
    remainder = bound("4.26") / (rootx * logd)
    return (prefactor * (correction * dilation * dilation + remainder)).hi


def enclose_product(d, x):
    if d <= 0 or d % 4 != 3:
        raise ValueError("a positive squarefree d = 3 mod 4 is required")
    lo = hi = 0
    for p, ol, oh, el, eh in prime_weights(x):
        residue = d % p
        if residue:
            symbol = pow(residue, (p-1)//2, p)
            if symbol == 1:
                lo += ol + el
                hi += oh + eh
            else:
                lo += el - oh
                hi += eh - ol
    f = Bound(Decimal(lo), Decimal(hi)) / SCALE
    err = error_bound(4*d, x)
    log_l = Bound(down.subtract(f.lo, err), up.add(f.hi, err))
    return bound(d).sqrt() * log_l.exp(), err
