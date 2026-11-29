"""Replay the complete least-prime-643 A245211 certificate."""

from functools import cache
from math import gcd, prod
import multiprocessing as mp
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "least-prime-619"
sys.path.insert(0, str(PREVIOUS))

import check_fixed_points as rational
import search_fixed_points as integer


Q9 = 188151224373458788753382563
Q9_AUX = 88803020996464183

# Complete factorizations of n - 1 and Lucas witnesses.  The auxiliary
# prime is proved first, so every factor used for Q9 is already prime.
CERTIFICATES = (
    (Q9_AUX, (2, 3, 37, 53, 243866573, 30949), 3),
    (Q9, (2, 3, 3, 61, 643, 3001, Q9_AUX), 5),
)


def certify_large_primes():
    proved = set()
    for q, factors, witness in CERTIFICATES:
        assert prod(factors) == q - 1
        assert all(r in proved or integer.prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1) // r, q) != 1
                   for r in set(factors))
        proved.add(q)
    return proved


def exceptional_shape():
    """Close the sole branch skipped by both exhaustive searches."""
    proved = certify_large_primes()
    assert Q9 in proved
    assert integer.term(9, 643)[0] == Q9

    # For (9,1,1,1,1,1), tau(n)+1 = 321.  Q9 is larger than 321 and is
    # therefore forced into an exponent-one component.  Its local moment
    # forces the prime 1613.  But T_1(1613)=7*461, and neither forbidden
    # prime below 643 can divide n or 321.
    target = 321
    successor = integer.term(1, Q9)[0]
    large_cofactor = 77764506870617395640993
    assert Q9 > target
    assert successor == 3 * 1613 * large_cofactor
    assert integer.prime(1613) and gcd(1613, target) == 1
    assert integer.term(1, 1613)[0] == 7 * 461
    assert target % 7 and target % 461
    assert 7 < 643 and 461 < 643
    return 1


def install_certified_shortcuts():
    """Expose the proved Q9 to both otherwise independent exact engines."""
    integer_prime = integer.prime

    @cache
    def certified_integer_prime(n):
        return True if n == Q9 else integer_prime(n)

    integer.prime = certified_integer_prime

    rational_prime = rational.is_prime

    def certified_rational_prime(n):
        return True if n == Q9 else rational_prime(n)

    rational.is_prime = certified_rational_prime

    known = rational.known_prime_divisors

    @cache
    def certified_known_prime_divisors(n):
        if n % Q9 == 0:
            return (Q9,) + known(n // Q9)
        return known(n)

    rational.known_prime_divisors = certified_known_prime_divisors


def search_tasks():
    tasks = []
    for a in range(1, 643):
        if a == 9:
            tasks.extend(((9, 10, 0, 4), (9, 10, 5, None)))
        else:
            tasks.append((a, a + 1, 0, None))
    return tasks


def integer_worker(task):
    a, b, lo, hi = task
    return integer.examine(643, a_min=a, a_max=b,
                           tail_min=lo, tail_max=hi)


def rational_worker(task):
    a, b, lo, hi = task
    return rational.verify(643, a_min=a, a_max=b,
                           tail_min=lo, tail_max=hi)


def main():
    closed = exceptional_shape()
    install_certified_shortcuts()
    tasks = search_tasks()
    workers = min(24, mp.cpu_count() or 1)
    with mp.Pool(workers) as pool:
        integer_results = pool.map(integer_worker, tasks)
    with mp.Pool(workers) as pool:
        rational_results = pool.map(rational_worker, tasks)

    integer_patterns = closed + sum(p for p, _, _ in integer_results)
    search_nodes = sum(n for _, n, _ in integer_results)
    integer_hits = [hit for _, _, hits in integer_results for hit in hits]
    rational_patterns = closed + sum(p for p, _ in rational_results)
    rational_hits = [hit for _, hits in rational_results for hit in hits]

    assert integer_patterns == rational_patterns == 44_771
    assert search_nodes == 212_199
    assert integer_hits == rational_hits == []
    print(643, integer_patterns, search_nodes, integer_hits,
          rational_patterns, rational_hits)
    print("1,716,766 ordered exponent patterns through least prime 643. "
          "The sole fixed point is 21.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the certificate with assertions enabled.")
    main()
