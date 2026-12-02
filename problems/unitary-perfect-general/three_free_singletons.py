"""Certify that a unitary perfect number coprime to 3 has >=3501 odd p with p||N."""
from fractions import Fraction
from itertools import repeat
from math import isqrt, prod

LIMIT = 120_000
SCALE = 10**17
MAX_SINGLETONS = 3_500
PIVOTS = (5, 7, 13, 19, 31, 37, 61, 73, 43, 11, 17, 23, 29, 67, 79,
          97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211,
          223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367,
          373, 379, 397, 409, 421)


def primes_up_to(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p + 1)
    return [p for p in range(2, n+1) if sieve[p]]


def ceil_div(n, d):
    return (n + d - 1) // d


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        exponent += 1
        n //= p
    return exponent


def exponent_classes(p):
    # The last entry represents all exponents at least that large.
    if p % 3 == 2:
        return (0, 2, 4)
    return (0, 1, 2, 3) if p == 7 else (0, 1, 2)


def verify():
    # First get a >= 40 for N = 2^a m, using exact rationals.
    ratio = Fraction(1)
    for r in range(41):
        if r:
            ratio *= 1 + Fraction(1, 6*r + 1)
        assert ratio * (1 + Fraction(1, 2**max(2, r-1))) < 2

    primes = primes_up_to(LIMIT)
    assert len(set(PIVOTS)) == len(PIVOTS) and set(PIVOTS) <= set(primes)
    candidates = [p for p in primes if p % 3 == 1]
    # Above LIMIT, prod(1+1/p²) <= prod_{n>LIMIT} n²/(n²-1) = (LIMIT+1)/LIMIT.
    scaled = ceil_div(SCALE * (LIMIT + 1), LIMIT)
    for p in primes:
        if p > 3:
            scaled = ceil_div(scaled*(p*p+1), p*p)
    baselines = [(1 + Fraction(1, 2**40)) * Fraction(scaled, SCALE)]
    levels = [exponent_classes(p) for p in PIVOTS]
    for p in PIVOTS:
        baselines.append(baselines[-1] / (1 + Fraction(1, p*p)))
    upgrade = {p: ceil_div(SCALE*p*(p+1), p*p+1) for p in [*candidates, LIMIT+1]}
    nodes = contradictions = excluded = depth = worst = 0

    def visit(row):
        nonlocal nodes, contradictions, excluded, depth, worst
        d = len(row)
        nodes += 1
        depth = max(depth, d)
        capacities = {p: e for p, e, cases in zip(PIVOTS, row, levels)
                      if e != cases[-1]}
        for q in capacities:
            for p, e, cases in zip(PIVOTS, row, levels):
                if 0 < e < cases[-1]:
                    capacities[q] -= valuation(p**e + 1, q)
            if capacities[q] < 0:
                contradictions += 1
                return

        base = baselines[d] * prod(1 + Fraction(1, p**e)
                                   for p, e in zip(PIVOTS, row) if e)
        upper = ceil_div(SCALE * base.numerator, base.denominator)
        remaining = MAX_SINGLETONS - row.count(1)
        selected = set(PIVOTS[:d])
        for p in candidates:
            if p in selected:
                continue
            label = next((q for q in capacities if (p+1) % q == 0), None)
            if label is not None:
                if capacities[label] == 0:
                    continue
                capacities[label] -= 1
            upper = ceil_div(upper * upgrade[p], SCALE)
            remaining -= 1
            if remaining == 0 or upper >= 2*SCALE:
                break
        # When the ceiling has already reached 2, the row must be subdivided.
        if upper < 2*SCALE:
            for gain in repeat(upgrade[LIMIT+1], remaining):
                upper = ceil_div(upper * gain, SCALE)
        if upper < 2*SCALE:
            excluded += 1
            worst = max(worst, upper)
            return
        if d == len(PIVOTS):
            raise ArithmeticError("Unresolved exponent classes", row)
        for e in levels[d]:
            visit((*row, e))

    visit(())
    count = MAX_SINGLETONS + 1
    assert len(candidates) >= count
    assert 2**(count-1) * prod(candidates[:count]) > 10**16336
    print(f"{nodes} states, {contradictions} budget contradictions, "
          f"{excluded} product exclusions, maximum depth {depth}")
    print(f"Largest product ceiling at an excluded leaf: {worst}/{SCALE}")
    print("At least 3501 odd primes of exponent one, v2(N) >= 3500, N > 10^16336")


if __name__ == "__main__":
    verify()
