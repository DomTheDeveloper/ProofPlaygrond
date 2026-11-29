"""Check the finite rows by independently growing a table of exponent vectors."""
from functools import cache
from math import gcd, prod


@cache
def valuations(n):
    factors = {}
    remaining = n
    p = 2
    while p*p <= remaining:
        while remaining % p == 0:
            factors[p] = factors.get(p, 0) + 1
            remaining //= p
        p += 1
    if remaining > 1:
        factors[remaining] = 1
    return factors


def first_candidate(k, p):
    """Preconditions: k > 1 and p is prime. Return (m, x) with y = 1."""
    a = valuations(k)
    m = k + 1
    while True:
        b = valuations(m)
        for x in range(1, p):
            if all((x*a.get(q, 0) + b.get(q, 0)) % p == 0 for q in a.keys() | b.keys()):
                return m, x
        m += 1


if __name__ == "__main__":
    for k in (4, 8, 12, 16, 18, 27, 36, 48, 64, 72):
        a = valuations(k)
        d = gcd(*a.values())
        primitive = prod(q**(e//d) for q, e in a.items())
        row = {p: first_candidate(k, p) for p in (2, 3, 5, 7, 11)}
        if k == 12:
            assert [m for m, _ in row.values()] == [27, 18, 54, 144, 144]
        print(f"k={k}: (minimum, x)={row}; eventual minimum={k*primitive}")
