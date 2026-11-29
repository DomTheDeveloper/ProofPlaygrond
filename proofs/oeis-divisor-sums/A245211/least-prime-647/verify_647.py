"""Replay the complete least-prime-647 A245211 certificate."""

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


Q1 = 970762578647
Q2 = 50279899112074078837835359
T72_COFACTOR = int(
    "124487687599232236500109775587858041023349312310503520748631089958340883928182496996811266610062973107887675879026678977108024217146473546913501068752646169212111147600337822773703038361254861049487403"
)

CERTIFICATES = (
    (Q1, (2, 7, 43, 163, 1979, 4999), 5),
    (2861302747, (2, 3, 17483, 27277), 2),
    (213046879936127, (2, 59, 631, 2861302747), 5),
    (263325943601052973, (2, 2, 3, 103, 213046879936127), 2),
    (5696793463865180017883, (2, 29, 373, 263325943601052973), 2),
    (Q2, (2, 3, 1471, 5696793463865180017883), 13),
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


def exceptional_shapes():
    """Close the five branches skipped by both exhaustive searches."""
    proved = certify_large_primes()
    assert Q1 in proved and Q2 in proved

    # Four orderings of (13,4,1,1,1).  Here tau(n)+1=561.  Q1 and Q2
    # are forced into distinct components.  If Q1 has exponent one then
    # T_1(Q1) forces the forbidden prime 5.  Otherwise Q1 has the unique
    # exponent four and Q2 has exponent one, but T_1(Q2) contains 3^4
    # while the target contains only one factor 3.
    assert integer.term(13, 647)[0] == Q1 * Q2
    target13 = 14 * 5 * 2 * 2 * 2 + 1
    assert target13 == 561 and Q1 > target13 and Q2 > target13
    assert integer.term(1, Q1)[0] == 5 * 29 * 83 * 1733 * 93089
    assert target13 % 5
    assert integer.term(1, Q2)[0] == \
        3**4 * 29201 * 42514947790198355999
    assert target13 % 9

    # Shape (72,1,1,1).  The target is 585 and the displayed exact
    # factorization forces 2851 and a prime divisor of the remaining
    # cofactor into distinct exponent-one slots.  T_1(2851) then forces
    # 1901, exhausting all three slots, while T_1(1901)=3803 forces a
    # fourth.  Coprimality rules out absorption or reuse at every step.
    target72 = 73 * 2 * 2 * 2 + 1
    assert target72 == 585
    assert integer.term(72, 647)[0] == 5 * 2851 * T72_COFACTOR
    assert T72_COFACTOR > 1
    assert all(integer.prime(q) for q in (2851, 1901, 3803))
    assert integer.term(1, 2851)[0] == 3 * 1901
    assert integer.term(1, 1901)[0] == 3803
    assert gcd(T72_COFACTOR, target72 * 2851 * 1901 * 3803) == 1
    assert gcd(target72, 2851 * 1901 * 3803) == 1
    return 5


def install_certified_shortcuts():
    proved = {q for q, _, _ in CERTIFICATES}
    integer_prime = integer.prime

    @cache
    def certified_integer_prime(n):
        return True if n in proved else integer_prime(n)

    integer.prime = certified_integer_prime
    rational_prime = rational.is_prime

    def certified_rational_prime(n):
        return True if n in proved else rational_prime(n)

    rational.is_prime = certified_rational_prime
    known = rational.known_prime_divisors

    @cache
    def certified_known_prime_divisors(n):
        factors = tuple(q for q in (Q1, Q2) if n % q == 0)
        rest = n
        for q in factors:
            while rest % q == 0:
                rest //= q
        return factors + known(rest)

    rational.known_prime_divisors = certified_known_prime_divisors


def search_tasks():
    tasks = []
    for a in range(1, 647):
        if a == 13:
            tasks.extend((
                (13, 14, 0, 9),
                (13, 14, 10, 20),
                (13, 14, 21, 54),
                (13, 14, 55, 162),
                (13, 14, 163, None),
            ))
        elif a == 72:
            tasks.extend(((72, 73, 0, 2), (72, 73, 3, None)))
        else:
            tasks.append((a, a + 1, 0, None))
    return tasks


def integer_worker(task):
    a, b, lo, hi = task
    return integer.examine(647, a_min=a, a_max=b,
                           tail_min=lo, tail_max=hi)


def rational_worker(task):
    a, b, lo, hi = task
    return rational.verify(647, a_min=a, a_max=b,
                           tail_min=lo, tail_max=hi)


def main():
    closed = exceptional_shapes()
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

    assert integer_patterns == rational_patterns == 44_909
    assert search_nodes == 736_675
    assert integer_hits == rational_hits == []
    print(647, integer_patterns, search_nodes, integer_hits,
          rational_patterns, rational_hits)
    print("1,761,675 ordered exponent patterns through least prime 647. "
          "The sole fixed point is 21.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the certificate with assertions enabled.")
    main()
