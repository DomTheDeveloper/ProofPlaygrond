"""Public polynomial lifts and rank-based enumeration for binary multiplication carries.

Run with python-flint. All solver entry points take N and public search settings.
Reference prime factors are used only by the separate validation scripts.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

from flint import fmpz_poly


def radix_digits(value, base, centered=False):
    """Canonical little-endian digit representation of a nonnegative integer."""
    if value < 0 or base < 2 or (centered and base < 3):
        raise ValueError("invalid value or radix")
    digits = []
    while value:
        value, digit = divmod(value, base)
        if centered and 2 * digit >= base:
            digit -= base
            value += 1
        digits.append(digit)
    return digits or [0]


def factor_lift(n, base, poly):
    """Extract and verify a proper divisor from a single polynomial."""
    if poly.is_zero():
        return None
    content = abs(int(poly.content()))
    divisor = gcd(n, content)
    if 1 < divisor < n:
        return divisor
    if poly.degree() <= 0:
        return None
    primitive = poly // content
    for piece, _multiplicity in primitive.factor()[1]:
        divisor = gcd(n, abs(int(piece(base))))
        if 1 < divisor < n:
            return divisor
    return None


def scheduled_radices(n):
    """Four predetermined block widths, depending only on the input bit length."""
    width = (n.bit_length() + 1) // 2
    return sorted({(2 * width + 2 * h) // (2 * h + 1) + 2 for h in (2, 3, 4, 5)})


def block_search(n, widths=None):
    """Try one centered polynomial per block width. Return (divisor, width) or None."""
    if n < 4:
        return None
    if n % 2 == 0:
        return 2, 1
    for width in scheduled_radices(n) if widths is None else widths:
        if width < 2:
            raise ValueError("centered power-of-two radix needs width at least two")
        base = 1 << width
        poly = fmpz_poly(radix_digits(n, base, centered=True))
        g = factor_lift(n, base, poly)
        if g is not None:
            return g, width
    return None


def features(kind, i, previous, n, root):
    prev = previous[-1] if previous else 0
    prev2 = previous[-2] if len(previous) > 1 else 0
    if kind == "lag1":
        return (prev,)
    if kind == "lag2":
        return (prev, prev2)
    if kind == "public8":
        return (1, prev, prev2, min(i + 1, n.bit_length() - i),
                (n >> i) & 1, (n >> (i + 1)) & 1, (root >> i) & 1,
                int(((i + 1) & ~n) == 0))
    raise ValueError("unknown feature map")


def reduce_row(basis, row):
    """Eliminate a rational feature row against pivot rows with observed labels."""
    row = [Fraction(x) for x in row]
    known = Fraction(0)
    for pivot, saved, label in basis:
        scale = row[pivot]
        if scale:
            known += scale * label
            for j in range(pivot, len(row)):
                row[j] -= scale * saved[j]
    pivot = next((j for j, x in enumerate(row) if x), None)
    return pivot, row, known


def extend_basis(basis, pivot, row, residual):
    divisor = row[pivot]
    new = (pivot, tuple(x / divisor for x in row), residual / divisor)
    return tuple(sorted((*basis, new), key=lambda entry: entry[0]))


def carry_candidates(n, kind, errors):
    """All feasible transcripts for an unknown rational linear rule with <= errors."""
    if n < 3 or n % 2 == 0 or errors < 0:
        raise ValueError("expected odd n >= 3 and a nonnegative error budget")
    bits = n.bit_length()
    root = isqrt(n)
    for count in range(min(errors, bits) + 1):
        for locations in combinations(range(bits), count):
            exceptional = frozenset(locations)
            stack = [((), ())]
            while stack:
                history, basis = stack.pop()
                i = len(history)
                if i == bits:
                    yield history
                    continue
                prev = history[-1] if history else 0
                bit = (n >> i) & 1
                lo = max(0, (prev - bit + 1) // 2)
                hi = (min(i + 1, bits - i) + prev - bit) // 2
                if i + 1 == bits:
                    hi = min(hi, 0)
                choices = range(lo, hi + 1)
                pivot, row, known = reduce_row(basis, features(kind, i, history, n, root))
                if i not in exceptional and pivot is None:
                    choices = ((int(known),) if known.denominator == 1 and lo <= known <= hi else ())
                for value in reversed(choices):
                    after = basis
                    if i not in exceptional and pivot is not None:
                        after = extend_basis(basis, pivot, row, value - known)
                    stack.append((history + (value,), after))


def recurrence_search(n, kind="lag1", errors=1):
    """Return (factor or None, number of completed candidate lifts tested)."""
    if n < 4:
        return None, 0
    if n % 2 == 0:
        return 2, 0
    digits = fmpz_poly(radix_digits(n, 2))
    correction = fmpz_poly([2, -1])
    tried = 0
    for trace in carry_candidates(n, kind, errors):
        tried += 1
        factor = factor_lift(n, 2, digits + correction * fmpz_poly(list(trace)))
        if factor is not None:
            return factor, tried
    return None, tried
