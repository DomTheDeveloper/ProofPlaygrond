"""Recover divisors from certified intervals with an odd-dimensional LLL basis."""

from math import comb, isqrt
from pathlib import Path
import subprocess

from sympy import Poly, symbols

VARIABLE = symbols("x")


def width_certified(n, lower, width, multiplicity):
    """Uniform determinant bound for every start >= lower and this width."""
    d = 2 * multiplicity + 1
    return (d ** (2 * d) * 2 ** ((d - 1) * d)
            * n ** (2 * multiplicity * (multiplicity + 1))
            * width ** (2 * d * (d - 1)) < lower ** (4 * multiplicity * d))


def certified_width_bits(n, lower, multiplicity):
    """Largest k with width 2^k certified, or -1 if no width is certified."""
    low, high = -1, n.bit_length()
    while high - low > 1:
        mid = (low + high) // 2
        if width_certified(n, lower, 1 << mid, multiplicity):
            low = mid
        else:
            high = mid
    return low


def recover_window(n, lower, width, multiplicity=2):
    """Return all proper divisors in [lower, lower+width) or reject an uncertified width.

    The basis is reduced by the local GMP executable reduce_basis. Hexadecimal
    transport keeps conversion independent of Python's decimal digit limit.
    """
    if not (multiplicity >= 1 and 2 <= lower <= isqrt(n) and width >= 1):
        raise ValueError("invalid multiplicity, lower bound or width")
    if not width_certified(n, lower, width, multiplicity):
        raise ValueError("window exceeds the determinant certificate")
    d = 2 * multiplicity + 1
    rows = []
    for degree in range(d):
        power = min(degree, multiplicity)
        shift = degree - power
        row = [0] * d
        for j in range(power + 1):
            row[shift + j] = (n ** (multiplicity - power) * comb(power, j)
                              * lower ** (power - j) * width ** (shift + j))
        rows.append(" ".join(format(v, "x") for v in row))
    output = subprocess.run([Path(__file__).with_name("reduce_basis")],
                            input="\n".join([str(d), *rows]) + "\n",
                            text=True, capture_output=True, check=True)
    vector = [int(v, 16) for v in output.stdout.split()]
    if len(vector) != d or not any(vector) or d * sum(v*v for v in vector) >= lower ** (2 * multiplicity):
        raise ArithmeticError("reduced vector failed the exact norm check")
    coefficients = []
    for j, v in enumerate(vector):
        coefficient, remainder = divmod(v, width ** j)
        if remainder:
            raise ArithmeticError("reduced vector failed column divisibility")
        coefficients.append(coefficient)
    polynomial = Poly.from_list(coefficients[::-1], gens=VARIABLE)
    divisors = set()
    for root in polynomial.ground_roots():
        if root.q == 1 and 0 <= root < width:
            candidate = lower + int(root)
            if 1 < candidate < n and n % candidate == 0:
                divisors.add(candidate)
    return sorted(divisors)
