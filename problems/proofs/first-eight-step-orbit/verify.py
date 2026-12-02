"""Exact certificate for van Tol's containment conjecture. Python 3, standard library."""
from functools import lru_cache
from math import isqrt

BOUND = 15_742_220_288
TARGET = 7_678_441
SPECIAL = [(727609, 6, 0), (1682, 7, 1), (7678441, 7, 0), (2946662912, 6, 0)]
ORBIT = (BOUND, TARGET, 6092672, 47089, 18554, 9271, 8669, 8667, -4535)


def primes_through(limit):
    live = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if live[p]:
            live[p*p::p] = bytes((limit - p*p)//p + 1)
    return [p for p in range(2, limit + 1) if live[p]]


primes = primes_through(isqrt(2*BOUND))


@lru_cache(maxsize=65536)
def sigma(n):
    out = 1
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            factor = 1
            while n % p == 0:
                n //= p
                factor = factor*p + 1
            out *= factor
    return out * (n + 1 if n > 1 else 1)


def step(n):
    return 4*n + 1 - sigma(2*n)


def check_squares():
    found = []
    count = 0
    for k in range(1, isqrt(BOUND) + 1, 2):
        m = k*k
        defect = sigma(m) - m
        u = 1
        while u*m <= BOUND:
            count += 1
            start = u*m
            if start > 2:
                x = m + 1 - (4*u - 1)*defect
                t = 1
                while x > 2:
                    x = step(x)
                    t += 1
                if t >= 6:
                    found.append((start, t, max(x, 0)))
            u *= 2
    assert count == 214187
    assert sorted(found) == sorted(SPECIAL)
    return count


def is_prime(q):
    if q < 2:
        return False
    for p in primes:
        if p*p > q:
            return True
        if q % p == 0:
            return False
    return True


def preimages():
    hits = set()

    def visit(u, c, s, first):
        # Smaller prime powers already chosen have product c and divisor sum s.
        limit = BOUND // (u*c)
        C = (4*u - 1)*s
        A = 4*u*c - C
        if A <= 0:
            return
        q, remainder = divmod(TARGET - 1 + C, A)
        if not remainder and primes[first-1] < q <= limit and is_prime(q):
            hits.add(u*c*q)
        for i in range(first, len(primes)):
            p = primes[i]
            if p*p > limit:
                break
            power, geom = p, 1 + p
            while True:
                if power > p and A*power - C*(geom-power) + 1 == TARGET:
                    hits.add(u*c*power)
                if power > limit // p:
                    break
                visit(u, c*power, s*geom, i + 1)
                power *= p
                geom += power

    u = 1
    while u <= BOUND:
        visit(u, 1, 1, 1)
        u *= 2
    return hits


if __name__ == '__main__':
    assert all(step(x) == y for x, y in zip(ORBIT, ORBIT[1:]))
    count = check_squares()
    assert preimages() == {BOUND}
    print('square-odd-part starters:', count)
    print('starters of that shape with lifetime >= 6:', sorted(SPECIAL))
    print('positive preimages of', TARGET, 'through', BOUND, ':', [BOUND])
    print('signed orbit:', ORBIT)
