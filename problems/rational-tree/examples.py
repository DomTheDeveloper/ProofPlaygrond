"""Compare rational first appearances and four-state integer counts to depth 17."""
from collections import Counter
from fractions import Fraction


def region(x):
    if x > 1:
        return "A"
    if x > 0:
        return "B"
    if x > -1:
        return "C"
    return "D"


def levels(limit):
    frontier = {Fraction(0)}
    seen = set(frontier)
    yield frontier
    for _ in range(limit):
        candidates = {x+1 for x in frontier}
        candidates.update(-1/x for x in frontier if x)
        frontier = candidates - seen
        seen.update(frontier)
        yield frontier


if __name__ == "__main__":
    counts = (0, 1, 0, 0)
    totals = []
    for depth, values in enumerate(levels(17)):
        totals.append(len(values))
        if depth:
            observed = Counter(region(v) for v in values)
            assert tuple(observed[k] for k in "ABCD") == counts
            a, b, c, _ = counts
            counts = (a+b, c, a, b)
        if depth >= 4:
            assert totals[-1] == totals[-2] + totals[-4]
        print(depth, len(values), min(values), max(values))
    assert totals[-1] == 466
