"""Factor a balanced semiprime using a public list of weighted square tests."""
import argparse
from dataclasses import asdict, dataclass
from json import dumps
from math import gcd, isqrt


def public_weights(cap):
    """Return sorted distinct weights of the retained Stern–Brocot vertices."""
    if cap < 2:
        raise ValueError("cap must be at least 2")
    weights = {1, 2}
    stack = [(1, 1, 1, 2)]
    while stack:
        a, b, c, d = stack.pop()
        if a*c*(a+c) >= cap:
            continue
        denominator, numerator = a+c, b+d
        weight = denominator*numerator
        if weight >= cap:
            continue
        weights.add(weight)
        stack.append((a, b, denominator, numerator))
        stack.append((denominator, numerator, c, d))
    return sorted(weights)


def proper_pair(n, divisor):
    if 1 < divisor < n and n % divisor == 0:
        return tuple(sorted((divisor, n//divisor), reverse=True))
    return None


@dataclass
class Search:
    cap: int
    count: int
    weights: int
    largest_weight: int
    gcd_prechecks: int = 0
    square_tests: int = 0
    multiplier: int | None = None
    offset: int | None = None
    pair: tuple | None = None


def solve(n, count=1, cap=None):
    """Inspect raw offsets 0 through count-1. The default cap covers q<p<=2q."""
    if n < 4 or count < 1:
        raise ValueError("expected N >= 4 and count >= 1")
    if cap is None:
        cap = max(2, isqrt(n)//(4*count) + 1)
    weights = public_weights(cap)
    result = Search(cap, count, len(weights), weights[-1])
    starts = []
    for m in weights:
        result.gcd_prechecks += 1
        pair = proper_pair(n, gcd(m,n))
        if pair is not None:
            result.multiplier, result.pair = m, pair
            return result
        t = 4*m*n
        starts.append((m, 1+isqrt(t-1), t))
    for j in range(count):
        for m, start, t in starts:
            x = start+j
            discriminant = x*x-t
            y = isqrt(discriminant)
            result.square_tests += 1
            if y*y != discriminant:
                continue
            pair = proper_pair(n, gcd((x+y)//2,n))
            if pair is not None:
                result.multiplier, result.offset, result.pair = m, j, pair
                return result
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int, help="public integer to factor")
    parser.add_argument("--count", type=int, default=1, help="raw checkpoints per weight (default 1)")
    parser.add_argument("--cap", type=int, help="override the cap selected from N and count")
    args = parser.parse_args()
    if args.N < 4 or args.count < 1 or (args.cap is not None and args.cap < 2):
        parser.error("expected N >= 4, --count >= 1, and --cap >= 2")
    print(dumps(asdict(solve(args.N, count=args.count, cap=args.cap))))


if __name__ == "__main__":
    main()
