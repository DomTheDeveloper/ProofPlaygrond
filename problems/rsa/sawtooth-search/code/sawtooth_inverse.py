"""Invert the one-based prime-product sawtooth. Position 1 contains 6."""

from bisect import bisect_left, bisect_right
from math import gcd, isqrt
from operator import index

from sympy import primerange

from hilo_catalog import index_from_prime_ranks, row_index
from sawtooth_search import DEFAULT_MAX_WORK, SearchLimitExceeded, getPairs


def sawtooth_index(n, *, max_work=DEFAULT_MAX_WORK):
    """Factor using the existing search, then count primes to obtain the address.

    max_work bounds the factor search only. The separate exact prime counts
    can be costly. The primality checks follow the getPairs contract.
    """
    return row_index(*getPairs(n, max_work=max_work))


class SawtoothIndex:
    """Reusable product tree for all rows with larger prime <= prime_cap."""

    def __init__(self, prime_cap):
        prime_cap = index(prime_cap)
        if prime_cap < 3:
            raise ValueError("prime_cap must cover at least primes 2 and 3")
        self.primes = tuple(primerange(2, prime_cap + 1))
        self._base = 1 << (len(self.primes) - 1).bit_length()
        self._products = [1] * (2 * self._base)
        self._products[self._base:self._base + len(self.primes)] = self.primes
        for node in range(self._base - 1, 0, -1):
            self._products[node] = self._products[2 * node] * self._products[2 * node + 1]

    def _product_mod(self, start, stop, modulus):
        """Product of primes[start:stop] modulo modulus, via disjoint tree nodes."""
        left = self._base + start
        right = self._base + stop
        residue = 1
        while left < right:
            if left % 2:
                residue = residue * (self._products[left] % modulus) % modulus
                left += 1
            if right % 2:
                right -= 1
                residue = residue * (self._products[right] % modulus) % modulus
            left //= 2
            right //= 2
        return residue

    def index(self, n):
        """Return the position, raising ValueError for any product outside the table."""
        n = index(n)
        primes = self.primes
        largest = primes[-1]
        error = "No product of two distinct indexed primes equals n"
        if n < 6 or n > largest * primes[-2]:
            raise ValueError(error)
        start = bisect_left(primes, (n + largest - 1) // largest)
        stop = bisect_right(primes, isqrt(n))
        q = gcd(n, self._product_mod(start, stop, n))
        p = n // q
        j = bisect_left(primes, q)
        k = bisect_left(primes, p)
        if not (j < k < len(primes) and primes[j] == q and primes[k] == p):
            raise ValueError(error)
        return index_from_prime_ranks(k + 1, j + 1)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="+", help="one or more products")
    parser.add_argument("--prime-cap", type=int, help="build one bounded index for all queries")
    parser.add_argument("--max-work", type=int, help="candidate limit for the factor search")
    args = parser.parse_args()
    if args.prime_cap is not None and args.max_work is not None:
        parser.error("--max-work applies only to the factor search")
    try:
        table = SawtoothIndex(args.prime_cap) if args.prime_cap is not None else None
        budget = DEFAULT_MAX_WORK if args.max_work is None else args.max_work
        for n in args.n:
            position = table.index(n) if table is not None else sawtooth_index(n, max_work=budget)
            print(n, position)
    except (SearchLimitExceeded, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
