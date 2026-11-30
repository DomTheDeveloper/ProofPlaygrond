"""Replay the finite examples in Cycles of clocked XOR recurrences.

Each check constructs the original permutation directly. Its cycles give an
independent count and allow random access to powers used in the conjugacy.
Run with python3 -I xor-cycle-conjugacy.py.
"""

from collections import Counter
from itertools import product


def linear(pair, n):
    x, y = pair
    return y, (-x - y) % n


def check_level(n, g, h, previous, standard):
    states = list(product(range(n), repeat=3))

    def step(state):
        t, x, y = state
        return (t + 1) % n, y, ((g(y) ^ h(t)) - x) % n

    visited = {}
    lengths = Counter()
    for start in states:
        if start in visited:
            continue
        cycle = []
        state = start
        while state not in visited:
            visited[state] = cycle, len(cycle)
            cycle.append(state)
            state = step(state)
        assert state == start
        lengths[len(cycle)] += 1
    assert lengths == {n: 1, 3 * n: (n * n - 1) // 3}
    if standard:
        assert len(visited[0, 0, 1][0]) == 3 * n

    def advance(state, exponent):
        cycle, i = visited[state]
        return cycle[(i + exponent) % len(cycle)]

    e = n if n % 3 == 1 else 2 * n
    third = pow(3, -1, n)
    conjugacy = {}
    for x, y in product(range(n), repeat=2):
        state = (0, x, y)
        first = advance(state, e)
        second = advance(state, 2 * e)
        assert first[0] == second[0] == 0
        b = linear(linear(first[1:], n), n)
        c = linear(second[1:], n)
        pair = tuple(third * (u + v + w) % n for u, v, w in zip((x, y), b, c))
        for t in range(n):
            assert state[0] == t
            conjugacy[state] = (t, *pair)
            state = advance(state, 1 - e)
        assert state == (0, x, y)

    assert len(set(conjugacy.values())) == len(states)
    for state in states:
        t, x, y = conjugacy[state]
        assert conjugacy[step(state)] == ((t + 1) % n, *linear((x, y), n))
        if previous:
            half = n // 2
            reduced = tuple(v % half for v in state)
            assert previous[reduced] == tuple(v % half for v in conjugacy[state])
    return conjugacy


def main():
    cases = (
        (lambda y: y, lambda t: t + 2),
        (lambda y: 5 * y + 1, lambda t: t ^ 7),
        (lambda y: y + 2 * y * y, lambda t: t ^ (t << 1)),
    )
    total = 0
    for i, (g, h) in enumerate(cases):
        previous = {}
        for k in range(1, 6):
            previous = check_level(2**k, g, h, previous, standard=(i == 0))
            total += len(previous)
    print(f'{len(cases)} families, moduli 2 through 32, {total} clocked states verified.')


if __name__ == '__main__':
    main()
