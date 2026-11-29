"""Solve the small Chomp examples and count replies to the three large bites."""
from collections import Counter
from functools import cache


def bite(rows, row, col):
    """Use one-based coordinates and remove trailing empty rows."""
    return tuple(n for n in rows[:row - 1] +
                 tuple(min(n, col - 1) for n in rows[row - 1:]) if n)


def options(rows):
    for row, length in enumerate(rows, 1):
        for col in range(1, length + 1):
            if (row, col) != (1, 1):
                yield (row, col), bite(rows, row, col)


@cache
def wins(rows):
    return any(not wins(child) for _, child in options(rows))


if __name__ == "__main__":
    for shape in [(1,), (5,), (2, 1), (2, 2), (4, 2), (3, 2, 1), (4, 4, 4)]:
        winning_bites = [move for move, child in options(shape) if not wins(child)]
        print(shape, winning_bites)
    for move in [(5, 36), (7, 30), (8, 26)]:
        shape = bite((42,) * 10, *move)
        removed = Counter(sum(shape) - sum(child) for _, child in options(shape))
        assert sum(removed.values()) == sum(shape) - 1
        print(move, shape, "next bites removing 1..5 cells:", [removed[k] for k in range(1, 6)])
