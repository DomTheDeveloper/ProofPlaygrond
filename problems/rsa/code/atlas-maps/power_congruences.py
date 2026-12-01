"""Public residues of p**k + q**k on the unit fiber uv = N (mod m)."""
from functools import lru_cache
from math import isqrt, prod
from operator import index


def valuation(n, ell):
    """Valuation of a positive integer."""
    if n <= 0 or ell < 2:
        raise ValueError("expected positive n and a prime base")
    e = 0
    while n % ell == 0:
        n //= ell
        e += 1
    return e


def _prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


@lru_cache(maxsize=64)
def degree_plan(k):
    """Odd eligible primes, universal or conditional status, and forced exponent."""
    k = index(k)
    if k < 1:
        raise ValueError("a power-sum degree must be positive")
    divisors = set()
    for d in range(1, isqrt(2*k) + 1):
        if (2*k) % d == 0:
            divisors.update((d, 2*k//d))
    rows = []
    for d in sorted(divisors):
        ell = d + 1
        if ell == 2 or not _prime(ell):
            continue
        universal = k % d == 0
        t = 1 + valuation(k, ell)
        rows.append((ell, universal, 2*t if universal else t))
    return tuple(rows)


def dyadic_exponent(n, k):
    if n % 2 == 0:
        return 0
    if k % 2:
        return 2 + int(n % 4 == 3)
    return 2 * (2 + valuation(k, 2)) + int(n % 8 in (3, 5))


def power_measurement(n, k):
    n, k = index(n), index(k)
    if n < 2 or k < 1:
        raise ValueError("expected N >= 2 and degree >= 1")
    exponents = {}
    if n % 2:
        exponents[2] = dyadic_exponent(n, k)
    for ell, universal, e in degree_plan(k):
        r = n % ell
        if r and (universal or pow(r, k, ell) == ell - 1):
            exponents[ell] = e
    modulus = prod(ell**e for ell, e in exponents.items())
    value = (1 + pow(n, k, modulus)) % modulus  # C2: exact public power-sum residue.
    return {"degree": k, "max_unit_modulus": modulus, "power_sum_residue": value,
            "prime_exponents": {str(ell): e for ell, e in exponents.items()}}


def _squared_modulus(r):
    dyadic = 1 << (6+int(r%8 in (3,5))) if r%2 else 1
    return dyadic * (9 if r%3 else 1) * (5 if r%5 in (2,3) else 1)


def quadratic_residues(n, packed=None):
    """Maximal unit modulus, squared sum and squared gap from one reduction."""
    n = index(n)
    if n < 2:
        raise ValueError("expected N >= 2")
    r = n % 1440
    m = _squared_modulus(r)
    if packed is None or r%6 not in (1,5):
        square = (r+1)**2 % m
    else:
        square = packed[2*(r//6) + int(r%6 == 5)]
    return m, square, (square-4*r) % m


def power_charts(n, degrees=(1, 2)):
    n = index(n)
    if n < 2:
        raise ValueError("expected N >= 2")
    # 2*2880=5760 covers N**2 as well as the squared sum and gap.
    # Adding 2880 is unnecessary in the residue formulas, even when r=0 or r=1.
    r = n % 2880
    rows = {}
    for degree in dict.fromkeys(degrees):
        k = index(degree)
        if k not in (1,2):
            rows[str(k)] = power_measurement(n,k)
            continue
        exponents = {}
        if r%2:
            exponents["2"] = dyadic_exponent(r,k)
        if k == 1:
            if r%3 == 2:
                exponents["3"] = 1
            m = (1 << exponents.get("2",0)) * (3 if r%3==2 else 1)
            value = (1+r) % m
        else:
            if r%3:
                exponents["3"] = 2
            if r%5 in (2,3):
                exponents["5"] = 1
            m = _squared_modulus(r)
            value = (1+r*r) % m
        rows[str(k)] = {"degree":k,"max_unit_modulus":m,"power_sum_residue":value,"prime_exponents":exponents}
    result = {"powers":rows}
    if "2" in rows:
        m = rows["2"]["max_unit_modulus"]
        square = (1+r)**2 % m
        result["squared_factor_coordinates"] = {"modulus":m,"sum_squared":square,"gap_squared":(square-4*r)%m}
    return result


def dickson_mod(degree, s, n, modulus):
    """D_k(s,N) modulo m in O(log(k+1)) modular arithmetic operations."""
    k, m = index(degree), index(modulus)
    if k < 0 or m < 1:
        raise ValueError("expected nonnegative degree and positive modulus")
    s, n = s % m, n % m
    left, right, weight = 2 % m, s, 1 % m
    for bit in bin(k)[2:]:
        odd = (left*right - s*weight) % m
        if bit == '0':
            left, right = (left*left - 2*weight) % m, odd
            weight = weight*weight % m
        else:
            left, right = odd, (right*right - 2*n*weight) % m
            weight = weight*weight*n % m
    return left


def dyadic_half_sum(n, a):
    """Eligibility of S=2a in *all* forced 2-adic power-sum tests for odd n."""
    if n % 2 == 0:
        raise ValueError("the half-sum chart requires an odd N")
    r = n % 8
    if r == 3:
        return a % 4 == 2
    if r == 7:
        return a % 4 == 0
    m = 8 if r == 1 else 16
    base = ((n + 1) // 2) % m
    return a % m in (base, -base % m)
