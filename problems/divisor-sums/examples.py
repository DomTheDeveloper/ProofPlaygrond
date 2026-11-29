"""Compare direct divisor sums with the prime-power moment at the paper's inputs."""
from math import isqrt, prod


def divisors(n):
    small = [k for k in range(1, isqrt(n) + 1) if n % k == 0]
    return small + [n // k for k in reversed(small) if k*k != n]


def factor_powers(n):
    p = 2
    while p*p <= n:
        exponent = 0
        while n % p == 0:
            exponent += 1
            n //= p
        if exponent:
            yield p, exponent
        p += 1
    if n > 1:
        yield n, 1


def prime_power_moment(prime, exponent):
    return sum((j + 1) * prime**j for j in range(exponent + 1))


def compare(n):
    if n < 1:
        raise ValueError("n must be positive")
    factors = list(factor_powers(n))
    full = prod(prime_power_moment(p, e) for p, e in factors)
    count = prod(e+1 for _, e in factors)
    terms = {d: d * len(divisors(d)) for d in divisors(n) if d < n}
    assert sum(terms.values()) == full - n*count
    return terms, full, sum(terms.values()) - n


if __name__ == "__main__":
    for n in (1, 21, 15, 33, 27, 45, 105):
        terms, full, residual = compare(n)
        print(f"n={n}: proper terms={terms}, T={full}, F-n={residual}")

    moment = prime_power_moment(653, 13)
    first_factor = 6_862_319
    second_factor = 8_019_485_273_745_814_583_387_438_525_839
    assert moment == first_factor * second_factor
    print(f"T_13(653) = {first_factor} * {second_factor} = {moment}")
