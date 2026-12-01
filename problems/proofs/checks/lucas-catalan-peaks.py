"""Finite checks for the arithmetic in Large prime–Lucas–Catalan representation counts."""
from math import comb, isqrt

def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, isqrt(p) + 1))]

def forcing_pair(t, p):
    while t:
        low, high = t % p, (t // p) % p
        if low != p - 1 and high >= (p + 1) // 2:
            return True
        t //= p * p
    return False

lucas = [2, 1]
for _ in range(400):
    lucas.append(lucas[-2] + lucas[-1])
for j in range(1, 101):
    assert lucas[4*j] == lucas[2*j]**2 - 2

primes = primes_upto(41)[1:]
catalans = [comb(2*t, t) // (t+1) for t in range(2048)]
for p in primes:
    squares = {i*i % p for i in range(p)}
    b = next(i for i in range(p) if (i+2) % p not in squares)
    assert all((b - lucas[4*j]) % p for j in range(1, 101))
    assert all(c % p == 0 for t,c in enumerate(catalans) if forcing_pair(t,p))
    assert sum(forcing_pair(t,p) for t in range(p*p)) == (p-1)**2 // 2
print("Lucas doubling, nonresidue classes, digit-pair counts and Catalan divisibility passed.")
