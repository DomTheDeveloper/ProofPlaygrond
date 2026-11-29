"""Exact three-dimensional lattice certificate for a window about a public cutoff."""
from math import isqrt


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def reduce_against(row, earlier, numerator, denominator):
    multiple = (2 * numerator + denominator) // (2 * denominator)
    if multiple:
        return [a - multiple * b for a, b in zip(row, earlier)]
    return row


def lll3(rows):
    """LLL with delta=3/4; both size reduction and Lovász tests use integers."""
    k = 1
    while k < 3:
        a, b, c = rows
        aa = dot(a, a)
        if k == 1:
            b = rows[1] = reduce_against(b, a, dot(a, b), aa)
            swap = 4 * dot(b, b) < 3 * aa
        else:
            ab = dot(a, b)
            area_sq = aa * dot(b, b) - ab * ab
            coefficient = aa * dot(b, c) - ab * dot(a, c)
            c = reduce_against(c, b, coefficient, area_sq)
            c = rows[2] = reduce_against(c, a, dot(a, c), aa)
            proj = aa * dot(c, c) - dot(a, c) ** 2
            swap = 4 * proj < 3 * area_sq
        if swap:
            rows[k - 1], rows[k] = rows[k], rows[k - 1]
            k = max(1, k - 1)
        else:
            k += 1
    return rows


def integer_roots(c):
    c0, c1, c2 = c
    if not c2:
        if not c1:
            if not c0:
                raise ValueError('The zero polynomial cannot certify a window')
            return []
        return [-c0 // c1] if c0 % c1 == 0 else []
    disc = c1 * c1 - 4 * c2 * c0
    if disc < 0 or isqrt(disc) ** 2 != disc:
        return []
    return sorted({b // (2 * c2) for b in [-c1 + isqrt(disc), -c1 - isqrt(disc)]
                   if b % (2 * c2) == 0})


def verify(n, t, radius, coeffs):
    """Return every divisor >=sqrt(n) within the window, using a checkable proof."""
    c0, c1, c2 = coeffs
    if not any(coeffs) or (c0 - c1 * t + c2 * t * t) % n:
        raise ValueError('Polynomial is outside the modular lattice')
    bound = abs(c0) + abs(c1) * radius + abs(c2) * radius ** 2
    if bound * bound >= n:
        raise ValueError('Polynomial norm does not certify this radius')
    roots = integer_roots(coeffs)
    return [t + x for x in roots if abs(x) <= radius and t + x > 1
            and (t + x) ** 2 >= n and n % (t + x) == 0]


def certificate(n, t, radius):
    rows = [[n, 0, 0], [t, radius, 0], [0, t * radius, radius * radius]]
    for row in lll3(rows):
        coeffs = [row[0], row[1] // radius, row[2] // (radius * radius)]
        if sum(map(abs, row)) ** 2 < n:
            return coeffs, verify(n, t, radius, coeffs)
    raise ArithmeticError('Increase the lattice dimension or reduce the radius')
