"""Direct square-collision counts and a relative estimate on the odd-semiprime promise."""

import argparse
from math import gcd, isqrt
from operator import index


def count_rows(n: int) -> int:
    """Return the exact count for any positive n, with a streaming row sum."""
    n = index(n)
    if n < 1:
        raise ValueError("the modulus must be positive")
    # Strip only the power of two. The odd component needs no factorization.
    two_power = n & -n
    odd_part = n // two_power
    odd_count = odd_part + 2 * sum(gcd(d, odd_part) for d in range(1, odd_part // 2 + 1))
    if two_power == 1:
        return odd_count
    exponent = two_power.bit_length() - 1
    return exponent * two_power * odd_count


def estimate_odd_semiprime(n: int, k: int) -> int:
    """Upper estimate A with k*(A-C)<C for a product of two distinct odd primes."""
    n, k = index(n), index(k)
    if n < 15 or n % 2 == 0 or isqrt(n) ** 2 == n:
        raise ValueError("expected a product of two distinct odd primes")
    if k < 1:
        raise ValueError("the inverse relative tolerance must be positive")

    # Each proper divisor on this promise is prime. Both scan orders give the
    # same estimate, even when k includes both primes, by symmetry of the formula.
    for d in range(3, min(k, isqrt(n)) + 1, 2):
        if n % d == 0:
            return (2 * d - 1) * (2 * (n // d) - 1)
    return 4 * n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int, help="a positive modulus")
    parser.add_argument("--inverse-tolerance", type=int, metavar="K",
                        help="return a relative upper estimate; requires two distinct odd primes")
    args = parser.parse_args()
    try:
        if args.inverse_tolerance is None:
            print(count_rows(args.N))
        else:
            print(estimate_odd_semiprime(args.N, args.inverse_tolerance))
    except ValueError as error:
        parser.exit(2, f"{error}\n")


if __name__ == "__main__":
    main()
