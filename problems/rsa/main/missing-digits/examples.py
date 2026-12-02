"""Reproduce the two hexadecimal target blocks and the two-solution cube."""
from collections import Counter
from itertools import product


def cover_table(columns):
    counts = Counter({0: 1})
    for column in columns:
        updated = counts.copy()
        for covered, ways in counts.items():
            if covered & column == 0:
                updated[covered | column] += ways
        counts = updated
    return counts


if __name__ == "__main__":
    base = 16
    visible = base**2 + base**4 + base**5
    for x0, x1 in product(range(2), repeat=2):
        low = (x0 + base*x1) * visible
        blocks = tuple(low // base**j % base for j in (2, 5))
        assert blocks == (x0, x0+x1)
        print((x0, x1), hex(low), blocks, "accepted:", blocks == (1, 1))

    covers = [(x, y, z) for x, y, z in product(range(2), repeat=3)
              if x+y == 1 and y+z == 1]
    assert cover_table([1, 3, 2])[3] == len(covers) == 2
    print("Cube solutions:", covers)
