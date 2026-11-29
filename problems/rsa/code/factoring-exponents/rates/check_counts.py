"""Exact arithmetic checks for the exponent and two ways of evaluating the terminal sum.

Run with Python 3.10+. The exhaustive checks use small cliques and arbitrary row weights.
No factoring benchmarks or large clique enumerations are performed.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def root_table():
    rho = Fraction(11, 12)
    lower, upper = Fraction(45, 44), Fraction(41, 40)
    print("Denominator  First round certified by the two exact envelopes")
    for k in (2, 3, 4, 5, 6, 7, 8, 12, 24, 100, 1000, 1_000_000):
        rounds = 1
        while k * upper * rho**rounds > 1:
            rounds += 1
        assert k * lower * rho ** (rounds - 1) > 1
        print(f"{k:11,d}  {rounds:3}")


def input_thresholds():
    first_bits = (9 * 48**16)**40
    with localcontext() as ctx:
        ctx.prec = 82
        gamma = (Decimal(12) / 11).ln() / Decimal(16).ln()
        print(f"Gamma = {gamma:.32f}")
        print(f"First positive round needs {Decimal(first_bits):.12E} input bits")
        log_48, log_9 = Decimal(48).log10(), Decimal(9).log10()
        log_bits_21 = 40 * ((log_48 + log_9/15) * 16**21 - log_9/15)
        print(f"Base-10 logarithm of the 21-round bit threshold = {log_bits_21:.16E}")
    assert first_bits > 2048
    s = 0
    while 2**(4*s + 2) < 2048:
        s += 1
    k, grid = 48, 3 * 48**8
    rows, width = 2**(s + 1), 8 * (2**s)**2 + 1
    cluster = 7 * (rows//grid + 2) * rows * width + 3 * (rows**2//grid + 2) * width
    label = (k * 10 * rows**2 * width + grid * cluster) // k**3
    assert (s, grid, label, k*k*label) == (3, 84537841287168, 90192960553530, 207804581115333120)
    print(f"At 2,048 bits the literal terminal sum has 2^({k*k*label:,}) indices")
    peak = max(i*(k-1-i) + k-1 for i in range(k))
    assert (peak, comb(k, 2), max(i*(k-i) for i in range(k+1))) == (599, 1128, 576)
    print(f"At K = 48 the cut update ranges over at most 2^(599 L) assignments per vertex")


def entry_index(labels, alphabet):
    index = 0
    for label in labels:
        index = alphabet * index + label
    return index


def literal_value(tables, alphabet, modulus):
    """The upstream square-array sum. A mismatched mirror or nonzero diagonal contributes zero."""
    k = len(tables)
    answer = 0
    for labels in product(range(alphabet), repeat=k*k):
        if any(labels[v*k+v] for v in range(k)):
            continue
        if any(labels[v*k+w] != labels[w*k+v] for v, w in combinations(range(k), 2)):
            continue
        weight = 1
        for v in range(k):
            row = (labels[v*k+w] for w in range(k) if w != v)
            weight = weight * tables[v][entry_index(row, alphabet)] % modulus
        answer = (answer + weight) % modulus
    return answer


def edge_value(tables, alphabet, modulus):
    """Reference evaluation with one label per undirected edge."""
    k = len(tables)
    edges = list(combinations(range(k), 2))
    incident = [[i for i, edge in enumerate(edges) if v in edge] for v in range(k)]
    answer = 0
    for labels in product(range(alphabet), repeat=len(edges)):
        weight = 1
        for table, positions in zip(tables, incident):
            index = entry_index((labels[i] for i in positions), alphabet)
            weight = weight * table[index] % modulus
        answer = (answer + weight) % modulus
    return answer


def cut_value(tables, alphabet, modulus):
    """Eliminate one vertex per step, retaining the sum indexed by labels crossing the cut."""
    k = len(tables)
    edges = list(combinations(range(k), 2))
    previous = {(): 1}
    for vertex, table in enumerate(tables):
        before = [edge for edge in edges if edge[0] < vertex <= edge[1]]
        after = [edge for edge in edges if edge[0] <= vertex < edge[1]]
        active = sorted(set(before) | set(after))
        old_positions = [active.index(edge) for edge in before]
        new_positions = [active.index(edge) for edge in after]
        incident = [i for i, edge in enumerate(active) if vertex in edge]
        assert len(active) == vertex * (k-1-vertex) + k-1
        current = {}
        for labels in product(range(alphabet), repeat=len(active)):
            old_key = tuple(labels[i] for i in old_positions)
            new_key = tuple(labels[i] for i in new_positions)
            index = entry_index((labels[i] for i in incident), alphabet)
            current[new_key] = (current.get(new_key, 0) + previous[old_key] * table[index]) % modulus
        previous = current
    return previous[()]


def compare_evaluators():
    # Every possible collection of binary-valued row tables on the triangle.
    all_rows = list(product(range(2), repeat=4))
    count = 0
    for tables in product(all_rows, repeat=3):
        assert cut_value(tables, 2, 11) == edge_value(tables, 2, 11)
        count += 1
    assert count == 4096
    print("All 4,096 collections of binary row tables on K=3 gave identical values.")

    # Odd and even moduli, nonbinary alphabets, non-Boolean row weights and larger cut updates.
    rng = Random(20261128)
    cases = [(1, 4), (2, 4), (3, 2), (3, 4), (4, 2), (4, 4), (5, 2), (6, 2)]
    for k, alphabet in cases:
        for modulus in (2, 6, 11):
            tables = [[rng.randrange(modulus) for _ in range(alphabet**(k-1))] for _ in range(k)]
            expected = edge_value(tables, alphabet, modulus)
            assert cut_value(tables, alphabet, modulus) == expected
            if alphabet**(k*k) <= 65536:
                assert literal_value(tables, alphabet, modulus) == expected
    print("The cut and edge sums also agreed in 24 seeded tests. The square sum was run in 12 of them.")
    for k, alphabet in ((2, 2), (3, 4), (4, 2), (5, 2)):
        modulus = 11
        table_length = alphabet**(k-1)
        tables = [[0] * table_length] + [[1] * table_length for _ in range(k-1)]
        assert cut_value(tables, alphabet, modulus) == 0
        tables[0][-1] = 1
        assert cut_value(tables, alphabet, modulus) == pow(alphabet, comb(k-1, 2), modulus)
    print("A one-entry change gave the predicted nonzero residue in four oracle examples.")


if __name__ == "__main__":
    root_table()
    input_thresholds()
    compare_evaluators()
