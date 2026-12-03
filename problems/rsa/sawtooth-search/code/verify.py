"""Finite verification for the Sawtooth Binary Search comparator subseries."""

from itertools import combinations

from sympy import primerange

import hilo_catalog
import sawtooth_search
from sawtooth_inverse import SawtoothIndex, sawtooth_index


def verify_current_search(limit=200):
    primes = list(primerange(2, limit))
    checked = 0
    for q, p in combinations(primes, 2):
        actual = sawtooth_search.getPairs(p * q, max_work=None)
        assert actual == (p, q), (p, q, actual)
        checked += 1
    return checked


def verify_inverse():
    # Enumerating rows supplies independent expected positions, including row ends.
    primes = list(primerange(2, 3182))
    table = SawtoothIndex(primes[-1])
    position = 0
    for row, p in enumerate(primes):
        for q in primes[:row]:
            position += 1
            assert table.index(p * q) == position
            if p < 200:
                assert sawtooth_index(p * q, max_work=None) == position

    # All integers through the cap squared include primes, repeated factors,
    # products with an unindexed prime, and composites with more than two factors.
    small = SawtoothIndex(19)
    products = [p * q for row, p in enumerate(small.primes) for q in small.primes[:row]]
    expected = {n: i for i, n in enumerate(products, 1)}
    for n in range(-1, 19**2 + 2):
        try:
            actual = small.index(n)
        except ValueError:
            assert n not in expected, n
        else:
            assert expected.get(n) == actual, (n, actual)
    return position


def main():
    products, pivots, methods = hilo_catalog.verify_small_comparisons()
    current = verify_current_search()
    positions = verify_inverse()
    print(
        f"historical audit: {products} products, {pivots} pivots per method, "
        f"{methods} methods passed"
    )
    print(f"bounded inverse: {positions} consecutive positions passed")
    print(f"current search: {current} distinct-prime products passed")


if __name__ == "__main__":
    main()

