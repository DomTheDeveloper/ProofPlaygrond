"""Exact tests for integer divisors on short pieces of the hyperbola xy=N.

Only the Python standard library is required. No primality or factoring routine
is called. The directional interpretation assumes distinct equal-bit primes.
"""
from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from functools import lru_cache
from math import gcd, isqrt, prod
from typing import Literal


def ceil_div(n: int, d: int) -> int:
    return -(-n // d)


def ceil_sqrt(n: int) -> int:
    return isqrt(n - 1) + 1 if n else 0


def factor_limits(n: int, bits: int) -> tuple[int, int]:
    if bits < 2 or n.bit_length() != 2 * bits or n % 2 != 1:
        raise ValueError("expected an odd full-width product of two equal-bit primes")
    return max(1 << (bits - 1), ceil_div(n, (1 << bits) - 1)), isqrt(n)


def log_midpoint(n: int, bits: int) -> int:
    """Floor of the original continuous geometric midpoint, via a fourth root."""
    return isqrt(isqrt(n**3 >> (2 * bits)))


def split_bands(lo: int, hi: int, depth: int):
    """A disjoint integer partition, bisected recursively on a log scale."""
    if depth < 0:
        raise ValueError("depth must be nonnegative")
    if lo > hi:
        return
    if depth == 0 or lo == hi:
        yield lo, hi
        return
    mid = isqrt(lo * hi)
    yield from split_bands(lo, mid, depth - 1)
    yield from split_bands(mid + 1, hi, depth - 1)


def tangent_slope(n: int, lo: int, hi: int) -> tuple[int, int]:
    """First Stern-Brocot fraction in (N/(hi+1)^2, N/lo^2].

    Its denominator is minimal. The floor of its point of tangency lies in
    [lo,hi]. Jump over whole continued-fraction runs with integer arithmetic.
    """
    lower_den, upper_den = (hi + 1)**2, lo**2
    left_num, left_den, right_num, right_den = 0, 1, 1, 0
    while True:
        a, b = left_num + right_num, left_den + right_den
        if a * lower_den <= n * b:
            jump = (n * left_den - left_num * lower_den) // (right_num * lower_den - n * right_den)
            left_num += jump * right_num
            left_den += jump * right_den
        elif a * upper_den > n * b:
            jump = (right_num * upper_den - n * right_den - 1) // (n * left_den - left_num * upper_den)
            right_num += jump * left_num
            right_den += jump * left_den
        else:
            return a, b


def _nearby_slopes(n: int, lo: int, hi: int):
    """Convergents to the slope that makes the two endpoint heights equal."""
    numerator, denominator = n, lo * hi
    bound = max(4, 4 * isqrt(lo // (hi - lo + 1)))
    h0, h1, k0, k1 = 0, 1, 1, 0
    while denominator:
        quotient, remainder = divmod(numerator, denominator)
        a, b = quotient*h1 + h0, quotient*k1 + k0
        if b > bound:
            break
        if a:
            yield a, b
        numerator, denominator = denominator, remainder
        h0, h1, k0, k1 = h1, a, k1, b


@lru_cache(maxsize=24)
def _units(modulus):
    return [(u, pow(u, -1, modulus)) for u in range(modulus) if gcd(u, modulus) == 1]


@lru_cache(maxsize=8192)
def _sum_residues(a, bn, modulus):
    return sorted({(a*u + bn*v) % modulus for u, v in _units(modulus)})


@dataclass
class Band:
    n: int
    lo: int
    hi: int
    a: int
    b: int
    modulus: int
    residues: list[int]
    discriminant_term: int
    start_rank: int
    end_rank: int

    @classmethod
    def make(cls, n: int, lo: int, hi: int, *, sieve: bool = True,
             slope: Literal["tangent", "fewest"] = "tangent"):
        if n < 2 or not 1 <= lo <= hi <= isqrt(n):
            raise ValueError("expected 1 <= lo <= hi <= floor(sqrt(N))")
        tangent = tangent_slope(n, lo, hi)
        modulus = prod(m for m in (16, 3, 5, 7) if gcd(n, m) == 1) if sieve else 1
        best = cls._from_slope(n, lo, hi, *tangent, modulus)
        if slope == "tangent":
            return best
        if slope != "fewest":
            raise ValueError("slope must be 'tangent' or 'fewest'")
        for a, b in _nearby_slopes(n, lo, hi):
            if best.cost == 0:
                break
            if (a, b) != tangent:
                other = cls._from_slope(n, lo, hi, a, b, modulus)
                if other.cost < best.cost:
                    best = other
        return best

    @classmethod
    def _from_slope(cls, n, lo, hi, a, b, modulus):
        bn = b*n
        residues = _sum_residues(a % modulus, bn % modulus, modulus)
        term = 4 * a * bn
        if a*lo**2 >= bn:
            first = a*lo + ceil_div(bn, lo)
        elif a*hi**2 <= bn:
            first = a*hi + ceil_div(bn, hi)
        else:
            first = ceil_sqrt(term)
        last = max(a*lo + bn//lo, a*hi + bn//hi)
        whole, part = divmod(first, modulus)
        start_rank = whole * len(residues) + bisect_left(residues, part)
        whole, part = divmod(last, modulus)
        end_rank = whole * len(residues) + bisect_right(residues, part)
        return cls(n, lo, hi, a, b, modulus, residues, term, start_rank, end_rank)

    @property
    def cost(self) -> int:
        """Number of admissible integer sums to exhaust the entire band."""
        return self.end_rank - self.start_rank

    def level(self, offset: int) -> int:
        periods, i = divmod(self.start_rank + offset, len(self.residues))
        return periods * self.modulus + self.residues[i]

    def covered_interval(self, checks: int) -> tuple[int, int] | None:
        """All integer positions settled after testing the first 'checks' levels."""
        if checks < 0:
            raise ValueError("checks must be nonnegative")
        if checks >= self.cost:
            return self.lo, self.hi
        next_level = self.level(checks)
        delta = next_level**2 - self.discriminant_term
        if delta <= 0:
            return None
        radius = isqrt(delta - 1)  # Strictly below the first untested line.
        lo = max(self.lo, ceil_div(next_level - radius, 2*self.a))
        hi = min(self.hi, (next_level + radius) // (2*self.a))
        return (lo, hi) if lo <= hi else None

    def test(self, limit: int | None = None) -> tuple[int | None, int]:
        """Return the first verified nontrivial divisor in the band and work used."""
        if limit is not None and limit < 0:
            raise ValueError("limit must be nonnegative")
        checks = self.cost if limit is None else min(limit, self.cost)
        for i in range(checks):
            s = self.level(i)
            delta = s*s - self.discriminant_term
            d = isqrt(delta)
            if d*d != delta:
                continue
            for top in (s - d, s + d):
                x, remainder = divmod(top, 2*self.a)
                if remainder == 0 and x > 1 and self.lo <= x <= self.hi and self.n % x == 0:
                    return x, i + 1
        return None, checks


@dataclass
class SignResult:
    above: bool | None
    factor: int | None
    checks: int
    chosen_side_cost: int


def plan_halves(n: int, bits: int, depth: int, *, slope="fewest", sieve=True):
    """Two lists, below/at and strictly above the original geometric midpoint."""
    lo, hi = factor_limits(n, bits)
    mid = log_midpoint(n, bits)
    return [[Band.make(n, a, b, slope=slope, sieve=sieve)
             for a, b in split_bands(left, right, depth)]
            for left, right in ((lo, min(mid, hi)), (max(lo, mid+1), hi))]


def sign_from_plan(sides: list[list[Band]], budget: int | None) -> SignResult:
    """An exhausted side gives a direction. An interrupted search is inconclusive."""
    if budget is not None and budget < 0:
        raise ValueError("budget must be nonnegative")
    costs = [sum(band.cost for band in side) for side in sides]
    side = int(costs[1] < costs[0])
    used = 0
    for band in sorted(sides[side], key=lambda band: band.cost):
        factor, count = band.test(None if budget is None else budget - used)
        used += count
        if factor is not None:
            return SignResult(bool(side), factor, used, costs[side])
        if count < band.cost:
            return SignResult(None, None, used, costs[side])
    return SignResult(not bool(side), None, used, costs[side])


def first_half_test(n: int, bits: int, depth: int = 6, budget: int = 10000) -> SignResult:
    """Determine whether p exceeds the original geometric midpoint, if certified."""
    return sign_from_plan(plan_halves(n, bits, depth), budget)
