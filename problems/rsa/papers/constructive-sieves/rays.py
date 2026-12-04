"""Exact product-capped Stern–Brocot neighbors for public rational inputs.

A ray (a, b) has slope b/a. The two sentinels (1, 0) and (0, 1)
bound all positive slopes. No input factorization is required.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
from typing import Iterator

Ray = tuple[int, int]
ZERO: Ray = (1, 0)
INFINITY: Ray = (0, 1)


@dataclass(frozen=True)
class Bracket:
    lower: Ray
    upper: Ray
    jumps: int


def _capped_steps(base: Ray, direction: Ray, cap: int) -> int:
    """Largest t >= 0 with product(base + t*direction) <= cap.

    The nonnegative inputs have determinant 1 or -1 and base fits the cap.
    """
    a, b = base
    c, d = direction
    cross = a * d + b * c
    if c * d == 0:
        return (cap - a * b) // cross
    return (isqrt(1 + 4 * c * d * cap) - cross) // (2 * c * d)


def bracket(cap: int, numerator: int, denominator: int) -> Bracket:
    """Tight closed bracket for a nonnegative rational, in quotient jumps.

    A representable slope returns its ray twice. ZERO and INFINITY can occur
    at the ends; jumps counts positive batched updates, including a final hit.
    """
    if cap < 1 or denominator <= 0 or numerator < 0:
        raise ValueError("cap and denominator must be positive, numerator nonnegative")
    if numerator == 0:
        return Bracket(ZERO, ZERO, 0)
    lower, upper = ZERO, INFINITY
    left, right = numerator, denominator
    jumps = 0
    while True:
        update_lower = left >= right
        if update_lower:
            base, direction = lower, upper
            quota = left // right
        else:
            base, direction = upper, lower
            quota = right // left
        limit = _capped_steps(base, direction, cap)
        if limit == 0:
            return Bracket(lower, upper, jumps)
        steps = min(quota, limit)
        moved = (base[0] + steps * direction[0], base[1] + steps * direction[1])
        jumps += 1
        if update_lower:
            lower = moved
            left -= steps * right
        else:
            upper = moved
            right -= steps * left
        if left == 0 or right == 0:
            return Bracket(moved, moved, jumps)
        if steps == limit:
            return Bracket(lower, upper, jumps)


def _upper_neighbor(ray: Ray, cap: int) -> Ray:
    if ray == ZERO:
        return (cap, 1)
    a, b = ray
    c = (-pow(b, -1, a)) % a if a > 1 else 0
    d = (1 + b * c) // a
    steps = _capped_steps((c, d), ray, cap)
    return (c + steps * a, d + steps * b)


def _successor(prev: Ray, current: Ray, cap: int) -> Ray:
    a, b = prev
    c, d = current
    multiplier = (a * d + b * c + isqrt(1 + 4 * c * d * cap)) // (2 * c * d)
    return (multiplier * c - a, multiplier * d - b)


def interval_rays(
    cap: int, lo_p: int, lo_q: int, hi_p: int, hi_q: int
) -> Iterator[Ray]:
    """Yield every positive ray from floor(lo) through ceil(hi), inclusive.

    This includes a bracketing ray just outside either endpoint if needed and
    available. For a singleton query equal to an admissible ray, yield it once.
    A point strictly beyond the cap's slope range yields one boundary ray.
    All products and comparisons are exact.
    """
    if lo_q <= 0 or hi_q <= 0 or lo_p * hi_q > hi_p * lo_q:
        raise ValueError("expected an ordered interval with positive denominators")
    start = bracket(cap, lo_p, lo_q)
    stop = bracket(cap, hi_p, hi_q).upper
    current = start.lower
    if current != ZERO:
        yield current
    if current == stop:
        return
    following = start.upper if current != start.upper else _upper_neighbor(current, cap)
    while following != INFINITY:
        yield following
        if following == stop:
            return
        current, following = following, _successor(current, following, cap)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cap", type=int)
    parser.add_argument("lo", type=Fraction, help="nonnegative rational slope")
    parser.add_argument("hi", nargs="?", type=Fraction, help="optional upper slope")
    args = parser.parse_args()
    if args.hi is None:
        result = bracket(args.cap, args.lo.numerator, args.lo.denominator)
        print(f"lower={result.lower} upper={result.upper} jumps={result.jumps}")
    else:
        for a, b in interval_rays(
            args.cap, args.lo.numerator, args.lo.denominator,
            args.hi.numerator, args.hi.denominator
        ):
            print(a, b)


if __name__ == "__main__":
    main()
