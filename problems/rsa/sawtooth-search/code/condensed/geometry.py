"""Exact public bounds for two distinct odd m-bit primes with a 2m-bit product."""

from math import isqrt

from sympy import integer_nthroot, nextprime

from tangent_window import tangent_window


def factor_interval(n):
    """Inclusive range for the smaller prime under the equal-width promise."""
    bits = n.bit_length()
    if n < 15 or n % 2 == 0 or bits % 2:
        raise ValueError("expected an odd product of even bit length")
    m = bits // 2
    cap = (1 << m) - 1
    lower = max(1 << (m - 1), (n + cap - 1) // cap) | 1
    upper = isqrt(n)
    return lower, upper - (1 - upper % 2)


def tile_size(n, lower):
    """Integer count in a tile satisfying 4*n*(size-1)^3 < lower^3."""
    return 1 + int(integer_nthroot((lower**3 - 1) // (4 * n), 3)[0])


def search_tiles(n, limit):
    """Return (factor or None, tiles examined, tiles in full cover)."""
    if limit < 0:
        raise ValueError("tile limit must be nonnegative")
    lower, upper = factor_interval(n)
    step = tile_size(n, lower)
    total = max(0, (upper - lower + step) // step)
    for i in range(min(total, limit)):
        start = lower + i * step
        found, _ = tangent_window(n, start, min(upper, start + step - 1))
        if found:
            return found[0], i + 1, total
    return None, min(total, limit), total


def center_wheel_bound(n, lower):
    """Return (guaranteed survivors, small divisor or None) for a full-period wheel."""
    first = isqrt(n - 1) + 1
    last = (n + lower**2) // (2 * lower)
    length = max(0, last - first + 1)
    period, residues = 2, 1
    prime = 3
    while period * prime <= length:
        character = pow(n % prime, (prime - 1) // 2, prime)
        if character == 0:
            return 0, prime
        period *= prime
        residues *= (prime + (1 if character == 1 else -1)) // 2
        prime = int(nextprime(prime))
    return (length // period) * residues, None


def modular_box_witness(n, a, b, modulus):
    """Exhibit x,y in the reciprocal boxes with xy == n (mod modulus).

    This tests only interval membership and a product congruence. The witness
    need not be prime, and its ordinary product can differ from n.
    """
    if not (2 <= a <= b <= isqrt(n) and 1 <= modulus <= b - a):
        raise ValueError("expected a full box of span at least the modulus")
    x = a + (1 - a) % modulus
    lower_y = (n + b - 1) // b
    y = lower_y + (n - lower_y) % modulus
    return x, y
