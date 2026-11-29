"""Exact interval tests for x^2 - 3*y^2 = -N in its reduced domain.

The two-or-zero representation count assumes N is a squarefree product of two
odd primes and N = 11 (mod 12). All local interval tests use integer arithmetic.
"""

from math import gcd, isqrt


def ceildiv(a, b):
    return -((-a) // b)


def root_bounds(n, denominator=3):
    """Floor and ceiling of sqrt(n / denominator)."""
    root = isqrt(n // denominator)
    return root, root + (denominator * root * root != n)


def sixth_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 5) // 6)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**6 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def convergent(a, b, limit):
    """Last ordinary convergent of rational a/b with denominator at most limit."""
    h0, h1, k0, k1 = 0, 1, 1, 0
    while b:
        digit, remainder = divmod(a, b)
        k = digit*k1 + k0
        if k > limit:
            break
        h0, h1 = h1, digit*h1 + h0
        k0, k1 = k1, k
        a, b = b, remainder
    return h1, k1


def points_at(n, u, v, k, left, right):
    """Recover points from one tangent intercept k = v*y - u*x."""
    det = v*v - 3*u*u
    square = 3*k*k - det*n
    if square < 0:
        return []
    z = isqrt(square)
    if z*z != square:
        return []
    points = []
    for signed in ((z, -z) if z else (0,)):
        x, xr = divmod(v*signed + 3*u*k, det)
        y, yr = divmod(u*signed + v*k, det)
        if not xr and not yr and left <= x <= right and y > 0:
            assert 3*y*y - x*x == n and v*y-u*x == k
            points.append((x,y))
    return points


def interval(n, left, right, radius=None):
    """Decide every x in the interval. For length <= 2*floor(N**(1/6))+1 the cost is <= 5 levels."""
    if not 1 <= left <= right <= isqrt(n // 2):
        raise ValueError('interval must lie in the reduced positive x domain')
    radius = sixth_root(n) if radius is None else radius
    if right-left > 2*radius or not radius**6 <= n < (radius+1)**6 or radius < 2:
        raise ValueError('choose a block of radius at most floor(N**(1/6)), N >= 64')
    mid = (left+right)//2
    _, slope_denominator = root_bounds(3*(n + mid*mid), 1)
    u, v = convergent(mid, slope_denominator, radius)
    det = v*v - 3*u*u
    assert u >= 0 and det > 0
    a0, a1 = root_bounds(v*v * (n + left*left))
    b0, b1 = root_bounds(v*v * (n + right*right))
    first = min(a1-u*left, b1-u*right)
    last = max(a0-u*left, b0-u*right)
    vertex = 3*u*u*n
    if det*left*left <= vertex <= det*right*right:
        _, first = root_bounds(det*n)
    tests = max(0, last-first+1)
    assert tests <= 5
    points = []
    for k in range(first, last+1):
        points.extend(points_at(n, u, v, k, left, right))
    return points, tests


def slopes(limit):
    """Farey fractions in increasing order from zero through one third."""
    if limit < 3:
        raise ValueError('order must be at least 3')
    a, b, c, d = 0, 1, 1, limit
    while 3*a <= b:
        yield a, b
        step = (limit+b)//d
        a, b, c, d = c, d, step*c-a, step*d-b


def tangent_window(n, u, v, levels):
    """Certify the whole x interval cut out by the first levels at a rational tangent."""
    det = v*v - 3*u*u
    _, first = root_bounds(det*n)
    last = first + levels - 1
    edge = isqrt(v*v * (3*last*last - det*n))
    left = max(1, ceildiv(3*u*last - edge, det))
    right = min(isqrt(n//2), (3*u*last + edge)//det)
    points = []
    for k in range(first, last+1):
        points.extend(points_at(n, u, v, k, left, right))
    return left, right, points


def factors_from_pair(n, points):
    if len(points) != 2 or points[0] == points[1]:
        raise ValueError('two distinct reduced representatives required')
    for x, y in points:
        if not 0 < x < y or x*x-3*y*y != -n:
            raise ValueError('an invalid reduced representative was supplied')
    roots = [(x * pow(y, -1, n)) % n for x, y in points]
    g = gcd(roots[0]-roots[1], n)
    if not 1 < g < n:
        raise ArithmeticError('the roots did not split the given product')
    return sorted((g, n//g))
