"""Finite verification for the Sawtooth Binary Search comparator subseries."""

from itertools import combinations

from sympy import primerange

import hilo_catalog
import sawtooth_search


def verify_current_search(limit=200):
    primes = list(primerange(2, limit))
    checked = 0
    for q, p in combinations(primes, 2):
        actual = sawtooth_search.getPairs(p * q, max_work=None)
        assert actual == (p, q), (p, q, actual)
        checked += 1
    return checked


def main():
    products, pivots, methods = hilo_catalog.verify_small_comparisons()
    current = verify_current_search()
    print(
        f"historical audit: {products} products, {pivots} pivots per method, "
        f"{methods} methods passed"
    )
    print(f"current search: {current} distinct-prime products passed")


if __name__ == "__main__":
    main()

