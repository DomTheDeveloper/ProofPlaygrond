"""Run exhaustive and large exact controls for rays.py using the standard library."""
from bisect import bisect_left
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd

from rays import INFINITY, ZERO, bracket, interval_rays


def direct(cap):
    positive = sorted(
        ((a, b) for a in range(1, cap + 1) for b in range(1, cap // a + 1)
         if gcd(a, b) == 1),
        key=lambda v: Fraction(v[1], v[0]),
    )
    rays = [ZERO, *positive, INFINITY]
    ratios = [Fraction(b, a) for a, b in rays[:-1]]
    return rays, ratios


def expected(ratios, x):
    idx = bisect_left(ratios, x)
    if idx < len(ratios) and ratios[idx] == x:
        return idx, idx
    return idx - 1, idx


def exhaustive():
    point_count = interval_count = 0
    endpoints = sorted({Fraction(p, q) for p in range(9) for q in range(1, 9)})
    for cap in range(1, 97):
        rays, ratios = direct(cap)
        for p in range(25):
            for q in range(1, 25):
                lo, hi = expected(ratios, Fraction(p, q))
                found = bracket(cap, p, q)
                assert (found.lower, found.upper) == (rays[lo], rays[hi])
                point_count += 1
        full = list(interval_rays(cap, 0, 1, cap + 1, 1))
        assert full == rays[1:-1]
        for ray in full:
            a, b = ray
            idx = ratios.index(Fraction(b, a))
            neighbor = rays[idx + 1]
            if neighbor != INFINITY:
                c, d = neighbor
                assert list(interval_rays(cap, b, a, d, c)) == [ray, neighbor]
        if cap > 32:
            continue
        for left, right in combinations_with_replacement(endpoints, 2):
            lo = expected(ratios, left)[0]
            hi = expected(ratios, right)[1]
            actual = list(interval_rays(cap, left.numerator, left.denominator,
                                        right.numerator, right.denominator))
            assert actual == rays[max(1, lo):min(hi + 1, len(rays) - 1)]
            interval_count += 1
    print(f"checked {point_count} point and {interval_count} interval cases against enumeration")


def extremal():
    for exponent in (4, 16, 64, 256, 2048):
        m = 2**exponent
        cap = m * (m + 1)
        cell = bracket(cap, m + 2, m + 1)
        assert (cell.lower, cell.upper, cell.jumps) == ((1, 1), (m, m + 1), 2)
        if exponent == 2048:
            print(f"{cap.bit_length()}-bit cap: {cell.jumps} jumps replace 2^{exponent}+1 unary updates")
    a, b = 1, 2
    for j in range(1, 512):
        hit = bracket(a * b, b, a)
        assert (hit.lower, hit.upper, hit.jumps) == ((a, b), (a, b), j)
        a, b = b, a + b
    print(f"Fibonacci control: {hit.jumps} jumps for a {(hit.lower[0] * hit.lower[1]).bit_length()}-bit cap")


def invalid():
    for inputs in ((0, 1, 1), (10, -1, 1), (10, 0, 0)):
        try:
            bracket(*inputs)
        except ValueError:
            continue
        raise AssertionError(inputs)
    for inputs in ((0, 1, 1, 1, 1), (8, 1, 2, 1, 3), (3, 0, 1, 1, 0)):
        try:
            list(interval_rays(*inputs))
        except ValueError:
            continue
        raise AssertionError(inputs)


if __name__ == "__main__":
    exhaustive()
    extremal()
    invalid()
