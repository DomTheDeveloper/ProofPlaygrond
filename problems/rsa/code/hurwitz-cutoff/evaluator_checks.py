"""Reproduce the tables and integer-arithmetic checks in Sawtooth Search IV."""

from fractions import Fraction
from functools import cache
from math import ceil, floor, gcd, isqrt, prod
import json

from verify_cutoff import cutoff_interval, kronecker_at_prime, local_factor, primes_through


def fundamental_part(magnitude):
    """Return d, f for an admissible negative discriminant -magnitude = d*f*f."""
    if magnitude <= 0 or magnitude % 4 not in (0, 3):
        raise ValueError("expected a positive discriminant magnitude congruent to 0 or 3 mod 4")
    remainder = magnitude
    kernel = -1
    for prime in primes_through(isqrt(magnitude)):
        exponent = 0
        while remainder % prime == 0:
            remainder //= prime
            exponent += 1
        if exponent % 2:
            kernel *= prime
    kernel *= remainder
    fundamental = kernel if kernel % 4 == 1 else 4 * kernel
    conductor = isqrt(-magnitude // fundamental)
    assert fundamental * conductor**2 == -magnitude
    return fundamental, conductor


def order_factor(d, conductor, prime):
    """Equation (2) evaluated from the fundamental discriminant and conductor."""
    power = 1
    while conductor % prime == 0:
        conductor //= prime
        power *= prime
    character = kronecker_at_prime(d, prime)
    previous_sigma = (power - 1) // (prime - 1)
    sigma = prime * previous_sigma + 1
    return Fraction(prime * (sigma - character * previous_sigma), power * (prime - character))


def half_sum_interval(odd_part):
    floor_root = isqrt(odd_part)
    lower = floor_root + (floor_root**2 != odd_part)
    return lower, isqrt(9 * odd_part // 8)


def midpoint_moment(n):
    """The rational mild-padding evaluator W0 on the balanced-pair promise."""
    if n <= 0 or n % 3 != 2:
        raise ValueError("expected a positive padded index congruent to 2 mod 3")
    padding = n & -n
    odd_part = n // padding
    lower, upper = half_sum_interval(odd_part)
    return Fraction(n * (2*padding - 1) * (odd_part + 1 + lower + upper), 2)


def decimal_string(units, places):
    return f"{units // 10**places}.{units % 10**places:0{places}d}"


def table_rows():
    rows = []
    for n0, padding, cutoff, places, expected in (
        (143, 2**16, 7, 4, "143.0015"),
        (143, 2**16, 11, 4, "156.0018"),
        (143, 2**16, 13, 4, "168.0016"),
        (187, 2**15, 11, 3, "203.998"),
        (187, 2**15, 17, 3, "216.006"),
    ):
        lower, upper = cutoff_interval(n0, padding, cutoff)
        units = round(lower * 10**places)
        assert units == round(upper * 10**places)
        assert decimal_string(units, places) == expected
        # Round endpoints outward for a reproducible human-readable enclosure.
        units_lo = floor(lower * 10**9)
        units_hi = ceil(upper * 10**9)
        rows.append({
            "N": n0, "padding": padding, "cutoff": cutoff, "rounded": expected,
            "lower": decimal_string(units_lo, 9), "upper": decimal_string(units_hi, 9),
        })
    return rows


def test_order_formula():
    compared = 0
    for magnitude in range(1, 2049):
        if magnitude % 4 not in (0, 3):
            continue
        d, f = fundamental_part(magnitude)
        for prime in primes_through(19):
            closed = order_factor(d, f, prime)
            assert closed == local_factor(-magnitude, prime)
            assert 0 < closed <= Fraction(prime, prime - 1)
            compared += 1
    return compared


def test_midpoint():
    cases = close = 0
    primes = primes_through(200)
    for q in primes:
        for p in primes:
            n0 = p*q
            if not (5 <= q < p <= 2*q and n0 <= 10_000):
                continue
            padding = 1 if n0 % 3 == 2 else 2
            n = n0 * padding
            exact = Fraction(n * (2*padding - 1) * (1+p) * (1+q), 2)
            error = abs(midpoint_moment(n) - exact)
            assert 256 * n0 * error**2 < n**4
            lower, upper = half_sum_interval(n0)
            assert lower <= (p+q)//2 <= upper
            # Under the close-factor condition, the first integer is the true half-sum.
            excess = (p-q)**2 - 4
            if excess < 0 or excess**2 < 64*n0:
                assert 2*lower == p+q
                close += 1
            cases += 1
    return {"balanced_inputs": cases, "close_factor_cases": close}


def intersection_example():
    n = 1009 * 1999
    lower, upper = half_sum_interval(n)
    survivors = list(range(lower, upper + 1))
    rows = []
    orbit_counts = []
    for prime in (3, 5, 7, 11, 13, 17, 19, 23):
        squares = {v*v % prime for v in range(prime)}
        passing = {v for v in range(prime) if (v*v - n) % prime in squares}
        assert len(passing) == (prime + kronecker_at_prime(n, prime)) // 2
        survivors = [v for v in survivors if v % prime in passing]
        rows.append({"prime": prime, "surviving_candidates": len(survivors)})
        orbit_counts.append(len(passing))
    assert survivors == [1504]
    assert [r["surviving_candidates"] for r in rows] == [57, 35, 19, 11, 7, 4, 2, 1]
    return {
        "N": n, "interval": [lower, upper], "initial_count": upper - lower + 1,
        "steps": rows, "survivor": survivors[0], "complete_residue_count": prod(orbit_counts),
    }


@cache
def square_residues(prime):
    return frozenset(x*x % prime for x in range((prime + 1)//2))


def intersection_census():
    """All balanced pairs with q >= 101 and pq <= one million."""
    limit = 1_000_000
    primes = primes_through(isqrt(2 * limit))
    test_primes = primes_through(151)[1:]
    checked = below_q = 0
    histogram = {}
    hardest = None
    for q in primes:
        if q < 101 or q*q >= limit:
            continue
        for p in primes:
            if p <= q:
                continue
            n = p*q
            if p > 2*q or n > limit:
                break
            lower, upper = half_sum_interval(n)
            candidates = list(range(lower, upper + 1))
            cutoff = 0
            for prime in test_primes:
                if len(candidates) == 1:
                    break
                if n % prime == 0:
                    continue
                residues = square_residues(prime)
                candidates = [u for u in candidates if (u*u - n) % prime in residues]
                cutoff = prime
            if candidates != [(p+q)//2]:
                raise AssertionError(f"census cutoff 151 did not isolate the true candidate for {n}")
            checked += 1
            below_q += cutoff < q
            histogram[cutoff] = histogram.get(cutoff, 0) + 1
            if hardest is None or cutoff > hardest["cutoff"]:
                hardest = {"N": n, "p": p, "q": q, "cutoff": cutoff}
    return {
        "inputs": checked, "isolated_below_smaller_prime": below_q,
        "maximum_first_cutoff_example": hardest,
        "first_cutoff_histogram": dict(sorted(histogram.items())),
    }


def jacobi(value, odd_modulus):
    """Jacobi symbol for a positive odd denominator, by quadratic reciprocity."""
    if odd_modulus <= 0 or odd_modulus % 2 == 0:
        raise ValueError("expected a positive odd denominator")
    sign = 1
    value %= odd_modulus
    while value:
        while value % 2 == 0:
            value //= 2
            if odd_modulus % 8 in (3, 5):
                sign = -sign
        if value % 4 == odd_modulus % 4 == 3:
            sign = -sign
        value, odd_modulus = odd_modulus % value, value
    return sign if odd_modulus == 1 else 0


def jacobi_period_example():
    n = 17*31
    wrong, true = half_sum_interval(n)
    assert (wrong, true) == (23, 24)
    d = wrong**2 - n
    modulus = 8*n*d
    units = rejected = 0
    for a in range(1, modulus, 2):
        if gcd(a, modulus) != 1:
            continue
        units += 1
        symbol = jacobi(d, a)
        assert symbol == (-1 if a % 8 in (3, 5) else 1)
        assert jacobi(true**2 - n, a) >= 0
        rejected += symbol == -1
    assert (units, rejected) == (3840, 1920)
    return {"N": n, "false_candidate": wrong, "true_candidate": true,
            "period": modulus, "units": units, "negative_symbols": rejected}


def main():
    print(json.dumps({
        "certified_table": table_rows(),
        "conductor_formula_checks": test_order_formula(),
        "midpoint_checks": test_midpoint(),
        "intersection_example": intersection_example(),
        "intersection_census": intersection_census(),
        "jacobi_period_example": jacobi_period_example(),
    }, indent=2))


if __name__ == "__main__":
    main()
