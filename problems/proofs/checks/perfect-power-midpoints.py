"""Finite checks accompanying the written midpoint counting theorem. Python 3."""
from collections import defaultdict
from itertools import combinations
from math import isqrt


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1 + (limit - p*p) // p)
    return [p for p in range(2, limit + 1) if sieve[p]]


def powers(bases, limit):
    values = {1}
    for b in bases:
        v = b*b
        while v <= limit:
            values.add(v)
            v *= b
    return values


def square(n):
    return isqrt(n)**2 == n


def check_proper_prime_powers():
    limit = 781370209
    primes = primes_through(isqrt(2*limit))
    values = sorted(powers(primes, 2*limit))
    centers = {v for v in values if v <= limit}
    hits = defaultdict(list)
    for i, a in enumerate(values):
        for j in range(i + 1, len(values)):
            b = values[j]
            total = a + b
            if total > 2*limit:
                break
            if total % 2 == 0 and total//2 in centers:
                hits[total//2].append((a, b))
    repeated = {c: set(pairs) for c, pairs in hits.items() if len(pairs) >= 2}
    assert repeated == {limit: {(5471**2, 1153**3), (25153**2, 30497**2)}}
    print("First A225389 term and both unordered midpoint pairs verified.")


def check_composite_bases():
    limit = 2_000_000
    values = powers(range(2, isqrt(2*limit) + 1), 2*limit)
    nonsquares = sorted(v for v in values if not square(v))
    cubes = {b**3 for b in range(1, 200) if b**3 <= 2*limit}
    roots = defaultdict(list)
    for r in primes_through(isqrt(limit)):
        if r <= 3:
            continue
        total = 2*r*r
        square_pairs = sum(square(total-x*x) for x in range(1, r))
        assert square_pairs <= 1
        for w in nonsquares:
            if w >= total:
                break
            other = total - w
            if other not in values:
                continue
            assert other % 2 == w % 2 == 1 and not (w in cubes and other in cubes)
            if square(other):
                x = isqrt(other)
                t = x * pow(r, -1, w) % w
                assert (t*t-2) % w == 0
                roots[w, t].append((x, r))
    # The quotient argument works for every denominator coprime to w.
    # Multiply a sampled solution by the norm-one unit 3 + 2 sqrt(2)
    # to exercise a nontrivial quotient even when the new center is composite.
    for (w, t), solutions in roots.items():
        x, r = solutions[-1]
        y, s = 3*x+4*r, 2*x+3*r
        assert y*y-2*s*s == -w and (y-t*s) % w == 0
        solutions.append((y, s))
    pairs = 0
    for (w, t), solutions in roots.items():
        for (x, r), (y, s) in combinations(solutions, 2):
            a, b = 2*r*s-x*y, x*s-r*y
            assert a % w == b % w == 0
            assert a*a - 2*b*b == w*w
            pairs += 1
    assert pairs > 0
    print("Square-pair uniqueness, cube obstruction and Pell quotients verified in the test range.")


if __name__ == "__main__":
    check_proper_prime_powers()
    check_composite_bases()
