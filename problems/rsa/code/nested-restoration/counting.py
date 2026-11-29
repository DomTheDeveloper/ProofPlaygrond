"""Small exhaustive checks of the dummy-branch and transcript-count arguments."""

from itertools import product


def alternate(table, depth, values=()):
    if len(values) == depth:
        return table[sum(bit << i for i, bit in enumerate(values))]
    return not any(alternate(table, depth, values + (bit,)) for bit in (0, 1))


def guarded(table, depth, target, values=()):
    if len(values) == depth:
        for i, symbol in enumerate(values):
            if symbol >= 2:
                return all(later >= 2 for later in values[i + 1:])
        return table[sum(bit << i for i, bit in enumerate(values))]
    hits = sum(guarded(table, depth, target, values + (s,))
               for s in range(target + 2))
    return hits == target


def check_guards():
    cases = 0
    for depth in (1, 2, 3):
        for table in product((False, True), repeat=2 ** depth):
            expected = alternate(table, depth)
            for target in (1, 2, 3):
                assert guarded(table, depth, target) == expected
                cases += 1
    return cases


def simulate(path, gaps):
    first = gaps[path % 2]
    second = gaps[2 if first > 0 else (path + 1) % 2]
    return (first, second), ((second > 0) != bool(path // 2))


def check_transcripts():
    codes = (None, -2, 0, 2)
    capacity = 4 * len(codes) ** 2
    cases = 0
    for gaps in product((-2, 0, 2), repeat=3):
        direct = 0
        pairs = 0
        for path in range(4):
            correct, accept = simulate(path, gaps)
            direct += accept
            for transcript in product(codes, repeat=2):
                pairs += accept and transcript == correct
        assert pairs == direct
        assert (2 * (capacity - 2 + pairs) == 2 * capacity) == (direct == 2)
        cases += 1
    return cases


if __name__ == "__main__":
    print(f"{check_guards()} guarded tables and {check_transcripts()} adaptive-oracle cases agreed.")
