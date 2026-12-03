"""Recover an exact semiprime square-collision count from an integer interval."""

from math import isqrt
from operator import index


def count_in_interval(n: int, lower: int, upper: int) -> int | None:
    """Return C(n) if it lies in [lower, upper], else None, for distinct odd primes.

    The caller supplies the interval. Each visited integer has the count's
    certified residue modulo 8, 16, 24, or 48, depending only on n.
    """
    n, lower, upper = index(n), index(lower), index(upper)
    if n < 15 or n % 2 == 0 or isqrt(n) ** 2 == n:
        raise ValueError("expected the product of two distinct odd primes")
    if lower < 0 or lower > upper:
        raise ValueError("expected a nonnegative ordered interval")

    stride = 16 if n % 4 == 3 else 8
    if n % 3 == 2:
        stride *= 3
    residue = (2 * n - 1) % stride
    first = lower + (residue - lower) % stride
    first_center = isqrt(n) + 1
    for candidate in range(first, min(upper, 4*n + 1 - 4*first_center) + 1, stride):
        # 4n+1-candidate is divisible by four on every chosen residue class.
        center = (4*n + 1 - candidate) // 4
        difference = center*center - n
        radius = isqrt(difference)
        if radius*radius == difference and center - radius > 1:
            return candidate
    return None
