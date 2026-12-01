"""Exact prime-power sum constraints as disjoint arithmetic progressions.

Theorem/proof companion to The Residue Engine. Prime-power counts have prior
art in Bower--Evans--Luo--Miller (arXiv:1212.2930) and Hittmeir
(arXiv:2205.10074v2). This implementation keeps the two singular lift branches
and emits stable residue classes without expanding the whole modulus.

Only public N and declared prime powers enter these routines. Rank/select
selects a MODULAR survivor; it does not identify the factor sum among survivors.
"""
from __future__ import annotations

from fractions import Fraction
from heapq import heappop, heappush
from math import gcd, isqrt
from typing import Iterable

Cylinder = tuple[int, int]  # (canonical residue, positive modulus)


def _odd_prime(p: int) -> bool:
    return p >= 3 and p % 2 == 1 and all(p % d for d in range(3, isqrt(p) + 1, 2))


def odd_count(n: int, p: int, exponent: int) -> int:
    """Cardinality of the exact unit-product sum image modulo p**exponent.

    Contract: p is an odd prime, exponent>=1, gcd(n,p)=1.
    """
    if exponent < 1 or not _odd_prime(p) or n % p == 0:
        raise ValueError("expected an odd prime power coprime to N")
    chi = 1 if pow(n % p, (p - 1) // 2, p) == 1 else -1
    if chi == -1:
        return (p - 1) * p ** (exponent - 1) // 2
    return ((p - 3) * p ** (exponent - 1) // 2 + 2
            + (p - 1) * sum(p ** (exponent - 2*j - 1)
                            for j in range(1, (exponent - 1)//2 + 1)))


def two_count(n: int, exponent: int) -> int:
    """Exact unit-product sum-image cardinality modulo 2**exponent, n odd."""
    if exponent < 1 or n % 2 == 0:
        raise ValueError("expected positive exponent and odd N")
    if exponent <= 2:
        return 1
    if exponent == 3:
        return 1 if n % 4 == 3 else 2
    if exponent == 4:
        return 2
    if n % 4 == 3:
        return 2 ** (exponent - 3)
    if n % 8 == 5:
        return 2 ** (exponent - 4)
    return (2 ** (exponent - 4) + (-1) ** (exponent - 1) + 9) // 3


def odd_prime_power_cylinders(n: int, p: int, exponent: int) -> tuple[Cylinder, ...]:
    """Return disjoint classes representing every compatible sum mod p**E.

    A class (r,m) accepts every integer s with s == r (mod m). Each m divides
    p**E. For a nonresidue N mod p all accepted base classes are already stable.
    For a residue N mod p only two singular classes are lifted at each level.
    Prime validation here is trial division; practical bases are small primes.
    """
    if n < 1 or exponent < 1 or not _odd_prime(p) or n % p == 0:
        raise ValueError("expected positive N and an odd prime power coprime to N")
    qr = {x*x % p for x in range(p)}
    stable: list[Cylinder] = []
    active: list[int] = []
    for s in range(p):
        discriminant = (s*s - 4*n) % p
        if discriminant == 0:
            active.append(s)
        elif discriminant in qr:
            stable.append((s, p))
    if not active:
        return tuple(stable)
    n_local = n % (p ** exponent)
    modulus = p
    for e in range(1, exponent):
        following: list[int] = []
        new_modulus = modulus * p
        for s in active:
            # The division is exact, including when its numerator is negative.
            assert (s*s - 4*n_local) % modulus == 0
            c = ((s*s - 4*n_local) // modulus) % p
            for digit in range(p):
                leading = (c + 2*s*digit) % p
                residue = s + digit*modulus
                if leading == 0:
                    following.append(residue)
                elif e % 2 == 0 and leading in qr:
                    stable.append((residue, new_modulus))
        active = following
        modulus = new_modulus
    stable.extend((s, modulus) for s in active)
    return tuple(sorted(stable, key=lambda pair: (pair[1], pair[0])))


def combine_cylinders(families: Iterable[Iterable[Cylinder]]) -> tuple[Cylinder, ...]:
    """CRT-intersect disjoint families supported on disjoint sets of primes.

    The resulting family is disjoint. Construction emits the Cartesian product
    of input cylinder families and charges that cost. It is not a free CRT join.
    """
    result: tuple[Cylinder, ...] = ((0, 1),)
    for family in families:
        rows = tuple(family)
        following: list[Cylinder] = []
        inverses: dict[tuple[int, int], int] = {}
        for r, m in result:
            for a, modulus in rows:
                if modulus < 1 or not 0 <= a < modulus:
                    raise ValueError("noncanonical cylinder")
                if gcd(m, modulus) != 1:
                    raise ValueError("families must have coprime modulus supports")
                key = (m, modulus)
                if key not in inverses:
                    inverses[key] = pow(m, -1, modulus) if modulus > 1 else 0
                digit = ((a - r) * inverses[key]) % modulus
                following.append((r + m*digit, m*modulus))
        result = tuple(following)
    return result


def two_power_cylinders(n: int, exponent: int) -> tuple[Cylinder, ...]:
    """Disjoint exact sum classes for odd n modulo 2**exponent.

    For n==3 or 7 mod8 the predicate stabilizes modulo8. For n==5 mod8
    it stabilizes modulo32. For n==1 mod8, normalize the half-sum by a
    public 2-adic square root of n and classify valuations of t*t-1.
    Ordinary discriminant-square modulo 2**E is NOT a sufficient test.
    """
    if n < 1 or exponent < 1 or n % 2 == 0:
        raise ValueError("expected positive odd N and positive exponent")
    if exponent <= 2:
        modulus = 1 << exponent
        return (((n+1) % modulus, modulus),)
    if n % 4 == 3:
        return (((n+1) % 8, 8),)
    if n % 8 == 5:
        if exponent <= 4:
            modulus = 1 << exponent
            residues = {(x + n*pow(x, -1, modulus)) % modulus
                        for x in range(1, modulus, 2)}
            return tuple((s, modulus) for s in sorted(residues))
        return tuple((2*a, 32) for a in range(1, 16, 2)
                     if (a*a-n-4) % 32 == 0)
    # n==1 mod8: one odd square root modulo2**E, by elementary digit lifting.
    root = 1
    for e in range(3, exponent):
        root += (((n-root*root) >> e) & 1) << (e-1)
    assert (root*root-n) % (1 << exponent) == 0
    normalized = []
    for sign in (-1, 1):
        modulus = 1 << (exponent-1)
        normalized.append((sign % modulus, modulus))
        for valuation in range(3, exponent-1, 2):
            precision = min(exponent-valuation-1, 3)
            unit = sign * (5 if valuation == 3 and precision == 3 else 1)
            modulus = 1 << (valuation+precision)
            residue = (sign + (1 << valuation)*(unit % (1 << precision))) % modulus
            normalized.append((residue, modulus))
    return tuple(sorted((((2*root*r) % (2*m), 2*m) for r, m in normalized),
                        key=lambda pair: (pair[1], pair[0])))


def density(cylinders: Iterable[Cylinder]) -> Fraction:
    """Exact natural density; requires a disjoint cylinder family."""
    return sum((Fraction(1, m) for _, m in cylinders), Fraction(0))


def count_interval(cylinders: Iterable[Cylinder], low: int, high: int) -> int:
    """Count compatible integers in inclusive [low,high], allowing negative low."""
    if low > high:
        return 0
    return sum((high-r)//m - (low-1-r)//m for r, m in cylinders)


def select(cylinders: Iterable[Cylinder], low: int, high: int, rank: int) -> int:
    """Return the 1-based rank-th modular survivor, using exact prefix counts."""
    rows = tuple(cylinders)
    total = count_interval(rows, low, high)
    if not 1 <= rank <= total:
        raise ValueError("rank outside the surviving interval")
    origin = low
    while low < high:
        midpoint = (low + high) // 2
        if count_interval(rows, origin, midpoint) >= rank:
            high = midpoint
        else:
            low = midpoint + 1
    return low


def iterate(cylinders: Iterable[Cylinder], low: int, high: int):
    """Increasing heap merge of the disjoint progressions in [low,high]."""
    heap = []
    for residue, modulus in cylinders:
        first = low + (residue - low) % modulus
        if first <= high:
            heappush(heap, (first, modulus))
    while heap:
        value, modulus = heappop(heap)
        yield value
        following = value + modulus
        if following <= high:
            heappush(heap, (following, modulus))


def square_mod_prime_power(value: int, p: int, exponent: int) -> bool:
    """Independent valuation criterion; no cylinder representation required."""
    residue = value % (p ** exponent)
    if residue == 0:
        return True
    valuation = 0
    while residue % p == 0:
        residue //= p
        valuation += 1
    if valuation % 2:
        return False
    remaining = exponent - valuation
    if p == 2:
        return residue % (2 ** min(3, remaining)) == 1
    return pow(residue % p, (p-1)//2, p) == 1
