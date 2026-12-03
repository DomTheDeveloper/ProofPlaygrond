"""Intersection sieve boxing for a promised odd distinct-prime semiprime."""

import argparse
from dataclasses import dataclass
from math import isqrt, lcm

from sympy import integer_nthroot, isprime, primepi

from boxing import ceil_div, intersect_box
from certificates import CharacterWheel, SquareClass, match_class


@dataclass(frozen=True)
class Result:
    status: str
    factors: tuple
    tested_boxes: int
    wheel_period: int
    wheel_records: int


def solve(n, records=(), *, equal_width=False, max_boxes=10000, max_period=100000):
    """Check records for splits, build affordable character masks, then cover q.

    An exhausted box budget returns 'unresolved'. equal_width additionally promises
    two half-width factors of an even-bit-length product. max_period limits only
    periodic tabulation; every supplied record is still considered for collisions.
    """
    if n < 15 or not n % 2 or max_boxes < 0 or max_period < 2:
        raise ValueError("expected an odd semiprime and nonnegative work limits")
    if equal_width and n.bit_length() % 2:
        raise ValueError("the equal-width option requires an even product bit length")
    period, used, tested = 2, [], 0

    def answer(d, source):
        q, p = sorted((d, n // d))
        if q*p != n or q == p or not isprime(q) or not isprime(p):
            raise ValueError("input does not satisfy the distinct-prime semiprime promise")
        return Result(source, (q, p), tested, period, len(used))

    first = {1: SquareClass(1, 1, 1)}
    for record in records:
        split = record.verify(n)
        if split is not None:
            return answer(split, "record gcd")
        if record.d in first:
            split = match_class(n, first[record.d], record)
            if split is not None:
                return answer(split, "square-class collision")
        else:
            first[record.d] = record
    for d in sorted(first, key=abs):
        if d == 1:
            continue
        candidate_period = lcm(period, abs(d) if d % 4 == 1 else 4*abs(d))
        if candidate_period <= max_period:
            used.append(first[d])
            period = candidate_period
    wheel = CharacterWheel(n, used, max_period) if used else None
    lower, upper = 3, isqrt(n)
    if equal_width:
        cap = (1 << (n.bit_length() // 2)) - 1
        lower = max(lower, ceil_div(n, cap))
    width = 4 * int(integer_nthroot(n, 6)[0])
    for base in range(lower, upper + 1, width):
        stack = [(base, min(upper, base + width - 1))]
        while stack:
            if tested >= max_boxes:
                return Result("unresolved", (), tested, period, len(used))
            a, b = stack.pop()
            tested += 1
            box = intersect_box(n, a, b, character_wheel=wheel)
            if box["factors"]:
                return answer(box["factors"][0], "box")
            if box["unresolved"]:
                mid = (a+b)//2
                stack.extend([(mid+1, b), (a, mid)])
    return Result("no divisor in domain", (), tested, period, len(used))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--record", type=int, nargs=3, action="append", default=[],
                        metavar=("D", "U", "V"))
    parser.add_argument("--equal-width", action="store_true")
    parser.add_argument("--max-boxes", type=int, default=10000)
    parser.add_argument("--address", action="store_true", help="also compute exact prime ranks")
    args = parser.parse_args()
    result = solve(args.n, [SquareClass(*r) for r in args.record],
                   equal_width=args.equal_width, max_boxes=args.max_boxes)
    print(result)
    if args.address and result.factors:
        q, p = result.factors
        a, b = int(primepi(p)), int(primepi(q))
        print("sawtooth position", (a-1)*(a-2)//2+b)
