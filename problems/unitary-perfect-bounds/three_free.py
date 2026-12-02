"""Exact finite certificate for the three-free unitary-perfect lower bound."""
from itertools import product
from math import isqrt, prod

CUTOFF = 16000
COUNT = 605
PIVOTS = (5, 7, 13)
# Last entry in each row means this exponent or greater.
CASES = ((0, 2, 4), (0, 1, 2, 3), (0, 1, 2))


def primes_up_to(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p + 1)
    return [p for p in range(2, limit + 1) if flags[p]]


def denominators(primes, exponents):
    caps = {p: e for p, e, levels in zip(PIVOTS, exponents, CASES)
            if e != levels[-1]}
    groups = {p: [] for p in (0, *caps)}
    for p in primes:
        if p < 5 or p in PIVOTS:
            continue
        seen = set()
        power = p
        while power <= CUTOFF:
            if power % 3 == 1:
                label = next((j for j in caps if (power + 1) % j == 0), 0)
                if label not in seen:
                    groups[label].append(power)
                    seen.add(label)
            power *= p
    pool = list(groups[0])
    for p, cap in caps.items():
        pool.extend(sorted(groups[p])[:cap])
    pool.extend(p**e for p, e in zip(PIVOTS, exponents) if e)
    # Artificial entries allow every component above the cutoff.
    pool.extend([CUTOFF + 1] * COUNT)
    return sorted(pool)[:COUNT]


def verify():
    # For r <= 40, the ith possible odd component is at least 6i+1.
    num = den = 1
    for r in range(41):
        if r:
            num *= 6*r + 2
            den *= 6*r + 1
        even = 2**max(2, r-1)
        assert (even+1)*num < 2*even*den
    primes = primes_up_to(CUTOFF)
    worst = (0, 1, None)
    for exponents in product(*CASES):
        values = denominators(primes, exponents)
        num = (2**40+1)*prod(x+1 for x in values)
        den = 2**40*prod(values)
        assert num < 2*den, exponents
        if num*worst[1] > worst[0]*den:
            worst = num, den, exponents
    num, den, row = worst
    print('36 cases verified; largest upper bound in row', row)
    print('largest upper bound rounded upwards to 9 decimal places:',
          (num*10**9+den-1)//den, '/ 1000000000')
    lower = sorted(p if p%3 == 1 else p*p for p in primes if p > 3)[:606]
    assert len(lower) == 606 and lower[-1] <= CUTOFF
    assert 2**606 * prod(lower) > 10**2295
    print('r >= 606; v2(n) >= 606; n > 10^2295')


if __name__ == '__main__':
    verify()
