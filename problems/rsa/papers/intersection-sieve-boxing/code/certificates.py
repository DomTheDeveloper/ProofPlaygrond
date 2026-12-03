"""Square-class records, exact periodic box counts and same-class gcd splits."""

from bisect import bisect_left
from dataclasses import dataclass
from math import gcd, lcm

from sympy import kronecker_symbol


@dataclass(frozen=True)
class SquareClass:
    d: int
    u: int
    v: int

    def verify(self, n):
        """Check the mapped congruence. Return an immediate proper gcd if exposed."""
        if n < 3 or n % 2 == 0 or self.d == 0:
            raise ValueError("expected an odd modulus and nonzero square class")
        if (self.u*self.u - self.d*self.v*self.v) % n:
            raise ValueError("invalid square-class congruence")
        for value in (self.u, self.v, self.d):
            g = gcd(value, n)
            if 1 < g < n:
                return g
        if gcd(self.d*self.u*self.v, n) != 1:
            raise ValueError("degenerate nonunit record")
        return None


def match_class(n, left, right):
    """Combine two records with the same integer residual. Return a divisor or None."""
    if left.d != right.d:
        raise ValueError("expected a common residual square class")
    for record in (left, right):
        direct = record.verify(n)
        if direct is not None:
            return direct
    x, y = left.u * right.v, right.u * left.v
    for z in (x-y, x+y):
        factor = gcd(n, z)
        if 1 < factor < n:
            return factor
    return None


class CharacterWheel:
    """Small-period odd-row wheel from verified records; construction cost is explicit."""

    def __init__(self, n, records, max_period=100_000):
        self.n = n
        if n < 3 or n % 2 == 0:
            raise ValueError("expected a positive odd modulus")
        period = 2
        ds = set()
        for record in records:
            factor = record.verify(n)
            if factor is not None:
                raise ValueError(f"record already splits the modulus by {factor}")
            d = record.d
            period = lcm(period, abs(d) if d % 4 == 1 else 4*abs(d))
            ds.add(d)
        if period > max_period:
            raise ValueError("wheel period exceeds the requested enumeration budget")
        self.period = period
        self.residues = sorted(r for r in range(period) if gcd(r, period) == 1
                               and all(kronecker_symbol(d, r) == 1 for d in ds))
        self.allowed = frozenset(self.residues)

    def accepts(self, candidate):
        return candidate % self.period in self.allowed

    def _count_below(self, stop):
        periods, rem = divmod(stop, self.period)
        return periods*len(self.residues) + bisect_left(self.residues, rem)

    def count(self, lower, upper):
        if upper < lower:
            return 0
        return self._count_below(upper + 1) - self._count_below(lower)
