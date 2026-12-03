"""Find a factor sum in a consecutive integer interval with Shanks matching."""
import argparse
import sys
from bisect import bisect_left
from dataclasses import dataclass
from math import gcd, isqrt


@dataclass
class Result:
    factors: tuple | None = None
    babies: int = 0
    giants: int = 0
    square_tests: int = 0
    short_order: int | None = None
    windows: int = 1


def factors_at_sum(n, s):
    discriminant = s*s - 4*n
    if discriminant < 0:
        return None
    d = isqrt(discriminant)
    if d*d != discriminant or (s - d) % 2:
        return None
    q, p = (s-d)//2, (s+d)//2
    if 1 < q <= p and p*q == n:
        return q, p
    return None


def first_sum(n):
    return 1 + isqrt(4*n - 1)


def recover_window(n, low, count, base=2):
    """Search the inclusive integer sums low through low+count-1 for a semiprime."""
    if n < 4 or count < 1 or low < 0:
        raise ValueError("expected N >= 4, low >= 0 and count >= 1")
    result = Result()
    root = isqrt(n)
    if root*root == n:
        if low <= 2*root < low+count:
            result.factors = (root, root)
        return result
    g = base % n
    common = gcd(g,n)
    if common == n:
        raise ValueError("base must be nonzero modulo N")
    if common > 1:
        pair = tuple(sorted((common,n//common)))
        if low <= sum(pair) < low+count:
            result.factors = pair
        return result
    width = 1+isqrt(count-1)
    babies = []
    power = 1
    for i in range(width):
        babies.append((power, i))
        power = power*g % n
        if power == 1:
            result.short_order = i+1
            break
    result.babies = len(babies)
    babies.sort()
    target = pow(g, n+1-low, n)

    def check(j):
        result.square_tests += 1
        result.factors = factors_at_sum(n, low+j)
        return result.factors is not None

    def index_of(value):
        i = bisect_left(babies, (value, -1))
        return babies[i][1] if i < len(babies) and babies[i][0] == value else None

    if result.short_order is not None:
        result.giants = 1
        first = index_of(target)
        if first is not None:
            for j in range(first, count, result.short_order):
                if check(j):
                    break
        return result

    inverse_step = pow(power, -1, n)
    for start in range(0, count, width):
        result.giants += 1
        i = index_of(target)
        if i is not None and start+i < count and check(start+i):
            break
        target = target*inverse_step % n
    return result


def recover_doubling(n, low, count, base=2):
    """Inspect consecutive disjoint windows of lengths 1, 2, 4, ... up to count."""
    if count < 1:
        raise ValueError("count must be positive")
    total = Result(windows=0)
    done, width = 0, 1
    while done < count:
        take = min(width, count-done)
        part = recover_window(n, low+done, take, base)
        total.windows += 1
        total.babies += part.babies
        total.giants += part.giants
        total.square_tests += part.square_tests
        if part.short_order is not None:
            total.short_order = part.short_order
        if part.factors:
            total.factors = part.factors
            break
        done += take
        width *= 2
    return total


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("N", type=int)
    cli.add_argument("--low", type=int, help="first candidate sum (default ceil(sqrt(4N)))")
    cli.add_argument("--count", type=int, help="number of consecutive sums (default bit length squared)")
    cli.add_argument("--base", type=int, default=2)
    cli.add_argument("--adaptive", action="store_true", help="double interval lengths from 1")
    cli.add_argument("--complete", action="store_true",
                     help="use adaptive intervals through the largest possible factor sum")
    args = cli.parse_args()
    if args.N < 4:
        cli.error("N must be at least 4")
    low = first_sum(args.N) if args.low is None else args.low
    count = args.N.bit_length()**2 if args.count is None else args.count
    if args.complete:
        if args.count is not None or args.low is not None:
            cli.error("--complete selects its own interval")
        count = args.N//2 + 3 - low
    search = recover_doubling if args.adaptive or args.complete else recover_window
    try:
        out = search(args.N, low, count, args.base)
    except ValueError as err:
        cli.error(str(err))
    if out.factors:
        print(f"q={out.factors[0]} p={out.factors[1]}")
    else:
        print("no factor sum in window under the semiprime assumption")
    print(f"babies={out.babies} giants={out.giants} square_tests={out.square_tests} short_order={out.short_order} windows={out.windows}")


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    main()
