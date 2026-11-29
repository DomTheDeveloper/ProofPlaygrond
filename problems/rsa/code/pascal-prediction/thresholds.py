"""Exact hit thresholds for the positive-correlation sufficient condition."""
from fractions import Fraction
from math import isqrt


def rates(k, t, menu):
    Q = 1 << t
    d = (k + t - 1) // t - 1
    total = Q * Q
    maximum = Q * (Q + menu * d) // 2
    first = (total + isqrt(d * Q**3)) // 2 + 1
    if not (2 * (first-1) - total)**2 <= d * Q**3 < (2 * first - total)**2:
        raise ArithmeticError("strict correlation threshold failed")
    return {"field": Q, "degree": d, "total": total, "maximum_hits": maximum,
            "maximum_fraction": Fraction(maximum, total), "first_guaranteed_hits": first,
            "menu_excluded_from_guarantee": maximum < first}


if __name__ == "__main__":
    for bits in (17, 18):
        print(bits, rates(463, bits, 97))
