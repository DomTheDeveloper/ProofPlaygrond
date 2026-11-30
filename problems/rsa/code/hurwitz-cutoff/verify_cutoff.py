"""Reproduce the finite Hurwitz cutoffs in paper.tex with rational intervals.

Run with Python 3.10 or newer. No third-party modules are required.
"""

from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod


def primes_through(bound):
    return [
        candidate
        for candidate in range(2, bound + 1)
        if all(candidate % d for d in range(2, isqrt(candidate) + 1))
    ]


def kronecker_at_prime(discriminant, prime):
    if prime == 2:
        if discriminant % 2 == 0:
            return 0
        return 1 if discriminant % 8 in (1, 7) else -1
    residue = pow(discriminant, (prime - 1) // 2, prime)
    return -1 if residue == prime - 1 else residue


def local_factor(discriminant, prime):
    """Euler factor, including all conductor layers at the given prime."""
    prefix = Fraction(0)
    scale = Fraction(1)
    while discriminant % (prime * prime) == 0:
        quotient = discriminant // (prime * prime)
        if quotient % 4 not in (0, 1):
            break
        prefix += scale
        scale /= prime
        discriminant = quotient
    character = kronecker_at_prime(discriminant, prime)
    return prefix + scale * Fraction(prime, prime - character)


def arctan_reciprocal_interval(denominator, terms=12):
    """Alternating-series bounds for arctan(1/denominator)."""
    partial = sum(
        Fraction((-1)**j, (2*j + 1) * denominator**(2*j + 1))
        for j in range(terms)
    )
    next_partial = partial + Fraction(
        (-1)**terms, (2*terms + 1) * denominator**(2*terms + 1)
    )
    return min(partial, next_partial), max(partial, next_partial)


@cache
def pi_interval():
    # Machin's formula gives pi = 16 arctan(1/5) - 4 arctan(1/239).
    low_5, high_5 = arctan_reciprocal_interval(5)
    low_239, high_239 = arctan_reciprocal_interval(239)
    return 16 * low_5 - 4 * high_239, 16 * high_5 - 4 * low_239


def cutoff_interval(odd_part, padding, bound):
    n = odd_part * padding
    if n % 3 != 2 or odd_part % 2 == 0:
        raise ValueError("requires odd N and padded n congruent to 2 modulo 3")
    if padding < 1 or padding & (padding - 1) or bound < 3:
        raise ValueError("requires a power-of-two padding and a cutoff of at least 3")
    primes = primes_through(bound)
    lower = upper = Fraction(0)
    scale = 10**13
    # For each positive trace coprime to 3, exactly one sign is 1 modulo 3.
    for t in range(1, isqrt(4 * n - 1) + 1):
        if t % 3 == 0:
            continue
        discriminant = t*t - 4*n
        root_floor = isqrt(-discriminant * scale**2)
        local_product = prod(local_factor(discriminant, prime) for prime in primes)
        weight = t*t * local_product
        lower += weight * root_floor
        upper += weight * (root_floor + 1)
    normalization = Fraction(2, n * (2*padding - 1) * scale)
    pi_low, pi_high = pi_interval()
    return lower * normalization / pi_high, upper * normalization / pi_low


def roots(n, t, modulus):
    return sum((x*x - t*x + n) % modulus == 0 for x in range(modulus))


def valuation(n, prime):
    exponent = 0
    while n % prime == 0:
        exponent += 1
        n //= prime
    return exponent


def verify_local_factors():
    count = 0
    for prime in (2, 3, 5, 7):
        # For j >= 5, sum p^(-ceil(j/2)) = 2 p^(-3) / (1 - 1/p).
        tail_bound = Fraction(prime, prime + 1) * 8 * Fraction(1, prime**3)
        tail_bound /= 1 - Fraction(1, prime)
        for n in (5, 7, 9, 10, 12, 15, 18, 21, 25, 28, 35, 44, 55):
            for t in range(-3, 4):
                prefix = Fraction(1)
                for j in range(1, 5):
                    modulus = prime**j
                    prefix += Fraction(roots(n, t, modulus), modulus)
                prefix *= Fraction(prime, prime + 1)
                local = local_factor(t*t - 4*n, prime)
                assert prefix <= local <= prefix + tail_bound
                count += 1
    return count


def verify_means():
    count = 0
    for prime in (2, 3, 5, 7):
        nonzero = 1 - Fraction(1, prime)
        for j in (1, 2, 3):
            modulus = prime**j
            for n in (1, 3, 4, 5, 6, 10, 12, 20, 25, 35, 49):
                b = valuation(n, prime)
                expected = 1 + j * nonzero if j <= b else (b + 1) * nonzero
                observed = sum(roots(n, t, modulus) for t in range(modulus))
                assert observed == modulus * expected
                count += 1
    return count


@cache
def six_hurwitz(magnitude):
    """Compute 6H(d) from all reduced forms, including imprimitive ones."""
    total = 0
    for a in range(1, isqrt(magnitude // 3) + 1):
        for b in range(-a, a + 1):
            c, remainder = divmod(b*b + magnitude, 4*a)
            if remainder or c < a:
                continue
            if b < 0 and (-b == a or c == a):
                continue
            if a == b == c:
                total += 2
            elif b == 0 and a == c:
                total += 3
            else:
                total += 6
    return total


def verify_exact_moments():
    primes = primes_through(200)
    count = 0
    for q in primes:
        for p in primes:
            n0 = p*q
            if q < 5 or not q < p <= 2*q or n0 > 10_000:
                continue
            s = 1 if n0 % 3 == 2 else 2
            n = s * n0
            six_times_w = sum(
                t*t * six_hurwitz(4*n - t*t)
                for t in range(1, isqrt(4*n - 1) + 1)
                if t % 3
            )
            assert six_times_w == 3 * n * (2*s - 1) * (p + 1) * (q + 1)
            count += 1
    return count


def rounded_six_places(value):
    units = round(value * 10**6)
    whole, fractional = divmod(units, 10**6)
    return f"{whole}.{fractional:06d}"


def main():
    assert verify_local_factors() == 364
    assert verify_means() == 132
    assert verify_exact_moments() == 167
    print("Verified 364 local-factor enclosures, 132 local means, and 167 exact moments.")
    expected = {
        1: ("142.783874", "155.122712", "167.544837"),
        1024: ("143.031613", "156.038799", "168.053639"),
    }
    for padding, row in expected.items():
        for bound, target in zip((7, 11, 13), row):
            lower, upper = cutoff_interval(143, padding, bound)
            assert rounded_six_places(lower) == rounded_six_places(upper) == target
            print(f"N=143  s={padding:4}  P={bound:2}  normalized={target}")
    for q, p in ((5, 7), (7, 13), (11, 13), (13, 23)):
        n = p*q
        count = sum(gcd(u, n) for u in range(n))
        assert count == (2*p - 1) * (2*q - 1)
        assert 4*n + 3 - count == 2 * (1 + p + q)


if __name__ == "__main__":
    main()
