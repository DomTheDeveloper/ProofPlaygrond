"""Two exact projections of an integer factor box, with shared modular witnesses."""

from functools import lru_cache
from math import gcd, isqrt, prod

DEFAULT_MODULI = (8, 3, 5, 7, 11)


def ceil_div(n, d):
    return -(-n // d)


def slope_pair(n, mid, budget):
    """Two neighboring Farey fractions bracketing n/mid², with determinant ±1.

    At an exact rational endpoint use its preceding convergent as a neighbor.
    """
    numerator, denominator = n, mid * mid
    p0, q0, p1, q1 = 0, 1, 1, 0
    while denominator:
        k, remainder = divmod(numerator, denominator)
        p2, q2 = p0 + k*p1, q0 + k*q1
        if q2 > budget:
            steps = (budget-q0) // q1
            return (p1,q1), (p0+steps*p1, q0+steps*q1)
        p0,q0,p1,q1 = p1,q1,p2,q2
        numerator,denominator = denominator,remainder
    if q0:
        return (p1,q1), (p0,q0)
    return (p1,q1), (budget*p1+1,budget)


def projection_bounds(n, lower, upper, a, b):
    """Inward rounding of the exact extrema of a*x+b*n/x, for real x in [L,U]."""
    left, right = a*lower*lower + b*n, a*upper*upper+b*n
    last = max(left//lower, right//upper)
    if a*lower*lower >= b*n:
        first = ceil_div(left,lower)
    elif a*upper*upper <= b*n:
        first = ceil_div(right,upper)
    else:
        first = isqrt(4*a*b*n - 1) + 1
    return first, last


@lru_cache(maxsize=None)
def projection_image(m, n_mod, a_mod, b_mod):
    return frozenset((a_mod*x+b_mod*y) % m
                     for x in range(m) for y in range(m) if (x*y-n_mod) % m == 0)


def marginal(n, bounds, slope, moduli, cap):
    first, last = bounds
    if last-first+1 > cap:
        return None
    a,b = slope
    masks = [(m, projection_image(m,n%m,a%m,b%m)) for m in moduli]
    return [s for s in range(first,last+1) if all(s%m in mask for m,mask in masks)]


def intersect_box(n, lower, upper, moduli=DEFAULT_MODULI, cap=128, character_wheel=None):
    """Count N-only feasibility certificates; every reported rejection is sound.

    None in either marginal triggers fallback to the available marginal evidence.
    A surviving fully enumerated box is also checked by integer multiplication.
    A one-projection square check finishes a fallback box if one list fits the cap.
    """
    if not 2 <= lower <= upper <= isqrt(n) or cap < 1:
        raise ValueError("invalid factor box or enumeration cap")
    if any(m < 2 or gcd(m,prod(moduli[:i])) != 1 for i,m in enumerate(moduli)):
        raise ValueError("moduli must be pairwise coprime and at least 2")
    low_y, high_y = ceil_div(n,upper), n//lower
    if character_wheel is not None:
        if character_wheel.n != n:
            raise ValueError("square-class wheel belongs to a different modulus")
        if not character_wheel.count(lower, upper) or not character_wheel.count(low_y, high_y):
            return dict(geo=None, slope_a=None, slope_b=None, marginal=None,
                        shared=False, boxed=False, deferred=False, unresolved=False,
                        enumerated=False, pair_tests=0, square_tests=0, factors=[],
                        preexcluded=True)
    width = upper-lower+1
    midpoint = (lower+upper)//2
    budget = max(1, isqrt(midpoint**3 // (n*width)))
    slopes = slope_pair(n,midpoint,budget)
    (a,b),(c,d) = slopes
    determinant = a*d-b*c
    if abs(determinant) != 1:
        raise ArithmeticError("expected unimodular neighboring fractions")
    spans = [projection_bounds(n,lower,upper,*slope) for slope in slopes]
    xs,ys = [marginal(n, span,slope,moduli,cap) for span,slope in zip(spans,slopes)]
    geo = all(lo<=hi for lo,hi in spans)
    a_ok, b_ok = xs is None or bool(xs), ys is None or bool(ys)
    marginal_ok = geo and a_ok and b_ok
    counted = xs is not None and ys is not None
    possible, coupled, factors = marginal_ok, marginal_ok, set()
    pair_tests = 0
    # A failure in either projection already excludes the box, even on fallback.
    if marginal_ok and counted:
        possible = coupled = False
        modulus = prod(moduli)
        for s in xs:
            for t in ys:
                pair_tests += 1
                x,y = determinant*(d*s-b*t), determinant*(a*t-c*s)
                if (x*y-n) % modulus:
                    continue
                if character_wheel is not None and not (
                        character_wheel.accepts(x) and character_wheel.accepts(y)):
                    continue
                possible = True
                if lower<=x<=upper and low_y<=y<=high_y:
                    coupled = True
                    if x*y == n:
                        factors.add(x)
    # If the second projection is too long to enumerate, the first finite
    # projection can still finish by a discriminant square test per surviving sum.
    fallback = coupled and not counted
    square_tests = 0
    complete = not fallback
    if fallback and (xs is not None or ys is not None):
        sums, (first, second) = (xs, slopes[0]) if xs is not None else (ys, slopes[1])
        for value in sums:
            square_tests += 1
            disc = value*value - 4*first*second*n
            if disc < 0:
                continue
            root = isqrt(disc)
            if root*root != disc:
                continue
            for numerator in (value-root, value+root):
                divisor, remainder = divmod(numerator, 2*first)
                if not remainder and lower <= divisor <= upper and n % divisor == 0:
                    factors.add(divisor)
        complete = True
    return dict(geo=geo, slope_a=geo and a_ok, slope_b=geo and b_ok,
                marginal=marginal_ok, shared=possible, boxed=coupled,
                deferred=fallback, unresolved=not complete, enumerated=counted,
                square_tests=square_tests,
                pair_tests=pair_tests, factors=sorted(factors), preexcluded=False)
