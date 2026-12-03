"""Exact replay of the norm-one probe's budget thresholds. Run with Python 3.9+."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def blocks(budget):
    """The single largest power of each prime at most the budget."""
    powers = []
    for prime in range(2, budget + 1):
        if is_prime(prime):
            value = prime
            while value * prime <= budget:
                value *= prime
            powers.append(value)
    return powers


def checkpoints(exponent, budget):
    odd = exponent
    while odd % 2 == 0:
        odd //= 2
    result = [odd]
    while result[-1] < exponent:
        result.append(result[-1] * 2)
    for block in blocks(budget):
        result.append(result[-1] * block)
    return result


def first_identity_histogram(order, steps):
    """Cycle generator indices are uniform in 0,...,order-1."""
    counts = Counter()
    for index in range(order):
        first = next((j for j, step in enumerate(steps) if index * step % order == 0),
                     len(steps))
        counts[first] += 1
    return counts


def observed_rate(p, q, sign_p, sign_q, budget):
    steps = checkpoints(p * q - sign_p * sign_q, budget)
    left = p - sign_p
    right = q - sign_q
    first = first_identity_histogram(left, steps)
    second = first_identity_histogram(right, steps)
    # Every pair with different first-identity times exposes exactly one factor.
    ties = sum(count * second[when] for when, count in first.items())
    return 1 - Fraction(ties, left * right)


def largest_prime_power(n):
    """Return Q(n); Q(1)=0 so a trivial residual is covered even at L=0."""
    largest = 0
    candidate = 2
    while candidate * candidate <= n:
        power = 1
        while n % candidate == 0:
            n //= candidate
            power *= candidate
        if power > 1:
            largest = max(largest, power)
        candidate += 1
    return max(largest, n) if n > 1 else largest


def check_case(p, q, sign_p, sign_q, budget):
    left = p - sign_p
    right = q - sign_q
    common = gcd(left, right)
    a, b = left // common, right // common
    two_part = common & -common
    c = Fraction(two_part**2 + 2, 3 * two_part**2)
    K = lcm(*range(1, budget + 1))
    survive = (a - gcd(a, K)) * (b - gcd(b, K))
    rate = observed_rate(p, q, sign_p, sign_q, budget)
    assert rate == 1 - (survive + c) / (a * b)
    threshold = min(largest_prime_power(a), largest_prime_power(b))
    covered = K % a == 0 or K % b == 0
    assert covered == (budget >= threshold)
    assert (rate >= Fraction(3, 4)) == (a * b >= 2 and covered)
    if not covered or a * b == 1:
        assert rate < Fraction(2, 3)
    return rate


def eisenstein_sign(r):
    # Independent Euler-criterion check of (-3/r)=(r/3) for the tested primes.
    value = pow(-3, (r - 1) // 2, r)
    sign = 1 if r % 3 == 1 else -1
    assert value == sign % r
    return sign


def check_public_budget(p, q):
    n = p * q
    if n % 3 == 0:
        assert n // 3 in (p, q)
        return "divisible by three"
    t = isqrt(n + 1)
    if t * t == n + 1:
        assert (t - 1, t + 1) == (q, p)
        return "square precheck"
    budget = (isqrt(n) + 1) // 6
    rate = check_case(p, q, eisenstein_sign(p), eisenstein_sign(q), budget)
    assert rate >= Fraction(3, 4)
    return "norm-one probe"


def main():
    primes = [r for r in range(3, 44, 2) if is_prime(r)]
    cases = 0
    routes = Counter()
    for q, p in combinations(primes, 2):
        for sign_p, sign_q in product((-1, 1), repeat=2):
            for budget in range(9):
                check_case(p, q, sign_p, sign_q, budget)
                cases += 1
        routes[check_public_budget(p, q)] += 1

    q, p = 239, 379
    assert is_prime(q) and is_prime(p) and p * q == 90581
    signs = eisenstein_sign(p), eisenstein_sign(q)
    before = check_case(p, q, *signs, 7)
    after = check_case(p, q, *signs, 8)
    assert (before, after) == (Fraction(3359, 5040), Fraction(5039, 5040))
    assert (isqrt(p * q) + 1) // 6 == 50
    assert check_public_budget(p, q) == "norm-one probe"
    assert check_case(11, 5, eisenstein_sign(11), eisenstein_sign(5), 1) == Fraction(3, 4)
    print(f"{cases} exact cyclic-checkpoint distributions passed.")
    print(f"{sum(routes.values())} public-budget cases passed: {dict(sorted(routes.items()))}.")
    print(f"N=90581: P(7)={before}, P(8)={after}; sufficient public budget 50.")


if __name__ == "__main__":
    main()
