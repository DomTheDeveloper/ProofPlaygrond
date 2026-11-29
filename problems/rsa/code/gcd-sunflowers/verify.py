"""Reproduce the finite witnesses. Run with Python 3.9 or later."""
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod


def factors(n):
    result = []
    for divisor in range(2, isqrt(n) + 1):
        while n % divisor == 0:
            result.append(divisor)
            n //= divisor
    if n > 1:
        result.append(n)
    return result


def verify_gcd(values, rank, petals):
    rows = [factors(n) for n in values]
    assert len(set(values)) == len(values)
    assert all(len(row) == len(set(row)) == rank for row in rows)
    count = 0
    for group in combinations(values, petals):
        pairwise = {gcd(a, b) for a, b in combinations(group, 2)}
        assert len(pairwise) > 1, group
        count += 1
    return dict(values=values, prime_factors=rows, rank=rank, tuple_size=petals,
                subsets_checked=count, equal_gcd_subsets=0)


def matching_number(edges):
    vertices = frozenset(v for edge in edges for v in edge)
    neighbors = {v: {b if a == v else a for a, b in edges if v in (a, b)} for v in vertices}

    @lru_cache(None)
    def best(remaining):
        if not remaining:
            return 0
        v = min(remaining)
        rest = remaining - {v}
        return max([best(rest)] + [1 + best(rest - {u}) for u in neighbors[v] & rest])

    return best(vertices)


def graph_witness(r):
    d = r - 1
    if d % 2 == 0:
        blocks = [list(combinations(range(d + 1), 2))] * 2
    else:
        removed = {(0, 1), (1, 2)} | {(i, i + 1) for i in range(3, d + 2, 2)}
        blocks = [sorted(set(combinations(range(d + 2), 2)) - removed)]
        blocks.extend([[(0, i) for i in range(1, d + 1)]] * ((d - 1) // 2))
    edges = sum(map(len, blocks))
    degree = max(max(Counter(v for edge in block for v in edge).values()) for block in blocks)
    matching = sum(matching_number(block) for block in blocks)
    expected = r * (r - 1) if r % 2 else r * (2 * r - 3) // 2
    assert edges == expected and max(degree, matching) <= d
    return dict(r=r, threshold=edges + 1, edges=edges, max_degree=degree, matching=matching)


def main():
    witnesses = [verify_gcd([15, 21, 35, 143, 187, 221], 2, 3),
                 verify_gcd([14, 22, 26, 35, 51, 55, 57, 65, 69, 77], 2, 4),
                 verify_gcd([30,174,310,555,1001,1309,1729,2146,2294,2697,
                             2737,3059,3289,3441,3553,4199,4495,4807,5083,5365], 3, 3)]
    lcm_examples = []
    for primes in ([2, 3, 5], [2, 3, 5, 7]):
        modulus = prod(primes)
        values = [modulus // p for p in primes]
        assert {lcm(a, b) for a, b in combinations(values, 2)} == {modulus}
        lcm_examples.append(dict(rank=len(primes)-1, full_product=modulus, values=values))
    print(json.dumps(dict(gcd_witnesses=witnesses, lcm_witnesses=lcm_examples,
                          graph_obstructions=[graph_witness(r) for r in range(3, 9)],
                          tower=[dict(depth=t, rank=3**t, vertices=6**t,
                                      count=10**((3**t-1)//2)) for t in range(4)]), indent=2))


if __name__ == "__main__":
    main()
