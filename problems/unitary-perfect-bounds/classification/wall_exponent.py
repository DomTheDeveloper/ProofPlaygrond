"""Independent exhaustive search for the eleven odd components when v2(n) = 18."""
from functools import lru_cache
from math import gcd, prod
from sympy import factorint, isprime


@lru_cache(80000)
def factors(n):
    result = tuple((int(p), int(e)) for p, e in factorint(n).items())
    if prod(p**e for p, e in result) != n:
        raise ArithmeticError("Incomplete factorization", n)
    if any(p >= 2**64 or not isprime(p) for p, _ in result):
        raise ArithmeticError("Unverified prime", n)
    return result


def wall_solutions():
    solutions = []
    nodes = 0

    def visit(a, b, lower, used, prefix, slots):
        nonlocal nodes
        nodes += 1
        if a <= b or (a & -a).bit_length() - 1 < slots:
            return
        required = dict(factors(b))
        if len(required) > slots or used & required.keys():
            return
        k = a - b
        if slots == 1:
            x, remainder = divmod(b, k)
            if not remainder and x >= lower and x % 2:
                bases = factors(x)
                if len(bases) == 1 and bases[0][0] not in used:
                    solutions.append((2**18, *prefix, x))
            return
        lower = max(lower, b // k + 1)
        upper = slots * b // k

        def possible(bound):
            values = []
            for p, e in required.items():
                x = p**e
                while x < bound:
                    x *= p
                values.append(x)
            values += [bound] * (slots - len(values))
            return b * prod(x+1 for x in values) >= a * prod(values)

        if lower > upper or not possible(lower):
            return
        left, right = lower, upper
        while left <= right:
            mid = (left+right) // 2
            if possible(mid):
                left = mid+1
            else:
                right = mid-1
        if len(required) == slots:
            candidates = []
            for p, e in required.items():
                x = p**e
                while x <= right:
                    if x >= lower:
                        candidates.append(x)
                    x *= p
        else:
            candidates = range(lower | 1, right+1, 2)
        for x in candidates:
            bases = factors(x)
            if len(bases) != 1:
                continue
            p, e = bases[0]
            if p in used or e < required.get(p, 0):
                continue
            u, v = a*x, b*(x+1)
            g = gcd(u, v)
            visit(u//g, v//g, x+1, used | {p}, (*prefix, x), slots-1)

    visit(2**19, 2**18+1, 3, set(), (), 11)
    return nodes, solutions


if __name__ == "__main__":
    nodes, solutions = wall_solutions()
    print("States:", nodes)
    print("Solutions:", solutions)
