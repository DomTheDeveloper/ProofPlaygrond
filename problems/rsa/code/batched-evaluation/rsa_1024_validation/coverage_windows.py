"""Exact public coverage/pruning of supplied dense shared-tooth sum windows.

This is an interval-geometry prototype, not a factor search.  Validation is
deliberately restricted to N <= 2**40 and at most 4096 supplied windows.
It takes no factors and performs no primality tests or divisor enumeration.
"""
from dataclasses import dataclass
from functools import total_ordering
from fractions import Fraction


def sign(z):
    return (z > 0) - (z < 0)


def sign_one(p, q, d):
    """Exact sign of p + q sqrt(d), d >= 0."""
    if not q or not d:
        return sign(p)
    if not p:
        return sign(q)
    if sign(p) == sign(q):
        return sign(p)
    difference = p * p - q * q * d
    return sign(p) if difference > 0 else sign(q) if difference < 0 else 0


def sign_two(p, q, d, r, f):
    """Exact sign of p + q sqrt(d) + r sqrt(f), without factoring."""
    left = sign_one(p, q, d)
    right = sign(r) if f else 0
    if not left:
        return right
    if not right or left == right:
        return left
    squares = sign_one(p * p + q * q * d - r * r * f, 2 * p * q, d)
    return left if squares > 0 else right if squares < 0 else 0


@total_ordering
@dataclass(frozen=True, eq=False)
class Endpoint:
    """(a + s sqrt(d))/c; c > 0, d >= 0, s in {-1,0,1}."""
    a: int
    s: int = 0
    d: int = 0
    c: int = 1

    def __post_init__(self):
        if self.c <= 0 or self.d < 0 or self.s not in (-1, 0, 1):
            raise ValueError("invalid quadratic-surd endpoint")

    @classmethod
    def rational(cls, value):
        value = Fraction(value)
        return cls(value.numerator, 0, 0, value.denominator)

    def compare(self, other):
        if not isinstance(other, Endpoint):
            other = Endpoint.rational(other)
        return sign_two(other.c * self.a - self.c * other.a,
                        other.c * self.s, self.d,
                        -self.c * other.s, other.d)

    def __lt__(self, other):
        return self.compare(other) < 0

    def __eq__(self, other):
        if not isinstance(other, (Endpoint, int, Fraction)):
            return NotImplemented
        return self.compare(other) == 0

    __hash__ = None


@dataclass(frozen=True)
class Window:
    a: int
    b: int
    lower: int
    upper: int
    label: int


@dataclass(frozen=True)
class Interval:
    left: Endpoint
    right: Endpoint
    label: int

    def contains(self, value):
        return self.left <= value <= self.right


def window_intervals(n, window, domain):
    """Closed p>0 intervals where lower <= a*n/p+b*p <= upper."""
    if not (2 <= n <= 2**40):
        raise ValueError("bounded demonstration requires 2 <= N <= 2**40")
    a, b, lo, hi = window.a, window.b, window.lower, window.upper
    if a <= 0 or b <= 0:
        raise ValueError("positive coefficients required")
    left, right = map(Endpoint.rational, domain)
    if left <= 0 or right < left:
        raise ValueError("positive ordered rational domain required")
    discriminant = hi * hi - 4 * a * b * n
    if hi <= 0 or lo > hi or discriminant < 0:
        return []
    outer_left = Endpoint(hi, -1, discriminant, 2 * b)
    outer_right = Endpoint(hi, 1, discriminant, 2 * b)
    lower_discriminant = lo * lo - 4 * a * b * n
    if lo > 0 and lower_discriminant > 0:
        candidates = [(outer_left, Endpoint(lo, -1, lower_discriminant, 2 * b)),
                      (Endpoint(lo, 1, lower_discriminant, 2 * b), outer_right)]
    else:
        candidates = [(outer_left, outer_right)]
    result = []
    for first, last in candidates:
        first, last = max(first, left), min(last, right)
        if first <= last:
            result.append(Interval(first, last, window.label))
    return result


def merge_intervals(intervals):
    ordered = sorted(intervals, key=lambda item: (item.left, item.right))
    merged = []
    for interval in ordered:
        if not merged or merged[-1].right < interval.left:
            merged.append(Interval(interval.left, interval.right, -1))
        elif merged[-1].right < interval.right:
            merged[-1] = Interval(merged[-1].left, interval.right, -1)
    return merged


def prune_windows(n, windows, domain):
    """Return parent labels whose dense windows preserve the complete union.

    Greedy is optimal for the number of selected interval branches.  It is
    not claimed optimal for parent-window count when one parent has 2 branches.
    """
    if len(windows) > 4096 or len({w.label for w in windows}) != len(windows):
        raise ValueError("at most 4096 windows with unique labels required")
    intervals = [interval for window in windows
                 for interval in window_intervals(n, window, domain)]
    ordered = sorted(intervals, key=lambda item: (item.left, item.right))
    components = merge_intervals(ordered)
    selected, index = [], 0
    for component in components:
        cursor = component.left
        first = True
        while first or cursor < component.right:
            best = None
            while index < len(ordered) and ordered[index].left <= cursor:
                candidate = ordered[index]
                index += 1
                if candidate.right >= cursor and (best is None or best.right < candidate.right):
                    best = candidate
            if best is None or (best.right == cursor and cursor < component.right):
                raise AssertionError("union construction left an impossible coverage gap")
            selected.append(best)
            cursor = best.right
            first = False
    labels = sorted({interval.label for interval in selected})
    return labels, components, selected


def direct_contains(n, window, p):
    """Exact rational membership baseline; not used by pruning."""
    p = Fraction(p)
    value = Fraction(window.a * n, 1) / p + window.b * p
    return window.lower <= value <= window.upper
