"""Recover a promised divisor in a certified interval by rational approximation."""

from math import isqrt


def last_convergent(numerator, denominator, max_denominator):
    """Last convergent with denominator at most max_denominator."""
    a0, a1, b0, b1 = 0, 1, 1, 0
    while denominator:
        quotient, remainder = divmod(numerator, denominator)
        a, b = quotient * a1 + a0, quotient * b1 + b0
        if b > max_denominator:
            break
        a0, a1, b0, b1 = a1, a, b1, b
        numerator, denominator = denominator, remainder
    return a1, b1


def tangent_window(n, lower, upper, max_centers=1):
    """Return (all smaller divisors in the window, number of candidate centers).

    Preconditions: 2 <= lower <= upper <= isqrt(n). If the exact enclosure
    exceeds max_centers, raise ValueError. Each returned divisor is verified
    by exact division. For semiprimes with distinct prime factors the smaller
    prime is the unique possible result. Empty means complete exclusion.
    """
    if not 2 <= lower <= upper <= isqrt(n):
        raise ValueError("expected a window in [2, isqrt(n)]")
    width = upper - lower
    if width == 0:
        return ([lower] if n % lower == 0 else []), 0

    square = lower * lower
    a, b = last_convergent(n, square, 2 * width)
    linear = (a * square - b * n) * width
    base = (a * square + b * n) * lower
    # Exact rational enclosure of a*x + b*n/x, rounded inward to integers.
    first = -(-(base + min(0, linear)) // square)
    last = ((base + max(0, linear)) * upper + b * n * width**2) // (square * upper)
    count = max(0, last - first + 1)
    if count > max_centers:
        raise ValueError(f"{count} candidate centers exceed limit {max_centers}")
    factors = set()
    for center in range(first, last + 1):
        discriminant = center**2 - 4 * a * b * n
        if discriminant < 0:
            continue
        root = isqrt(discriminant)
        if root * root != discriminant:
            continue
        for scaled in (center - root, center + root):
            divisor, remainder = divmod(scaled, 2 * a)
            if not remainder and lower <= divisor <= upper and not n % divisor:
                factors.add(divisor)
    return sorted(factors), count
