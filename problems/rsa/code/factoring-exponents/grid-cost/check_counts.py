"""Exact checks of schedule arithmetic and of the finite product-moment inequality on small graphs."""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from math import comb


def terminal_coordinates(grid):
    groups = 48
    rows, width = 16, 513  # pA(3) and fw(3), fixed by sOf(2048) = 3.
    cluster = (7 * (rows // grid + 2) * rows * width
               + 3 * (rows**2 // grid + 2) * width)
    label = (groups * 10 * rows**2 * width + grid * cluster) // groups**3
    return groups**2 * label


def schedule_checks():
    for groups in range(2, 513):
        threshold = groups**2 + 4 * comb(groups, 2) * groups**4
        assert threshold < 3 * groups**6
    specs = (
        ("Eighth-power grid", 3 * 48**8, 207_804_581_115_333_120, 16),
        ("Sixth-power grid", 3 * 48**6, 90_192_961_866_240, 12),
        ("Read-k grid (paper)", 8 * 48**4 * (48-1).bit_length(), 626_341_317_120, 8),
    )
    with localcontext() as ctx:
        ctx.prec = 40
        for name, grid, expected, base in specs:
            assert terminal_coordinates(grid) == expected
            first = (grid**2)**40
            assert first > 2048
            gamma = (Decimal(12)/11).ln() / Decimal(base).ln()
            print(f"{name}: G(48)={grid:,}; coordinates={expected:,}; first round={Decimal(first):.9E} bits; gamma={gamma:.12f}")
    assert 2 * 11**7 > 12**7
    print("The counting inequality for K=2 through 512 and three schedule counts checked.")


def check_graph(weights, colors):
    edges = list(combinations(range(4), 2))
    copies = [edge for edge, weight in zip(edges, weights) for _ in range(weight)]
    bound = max(sum(v in edge for edge in copies) for v in range(4))
    if not bound:
        return
    z = Fraction(3, 2)
    totals = []
    for assignment in product(range(colors), repeat=4):
        load = sum({assignment[i], assignment[j]} == {0, 1} for i, j in copies)
        forward = sum(weight * (assignment[i] == 0 and assignment[j] == 1)
                      for (i, j), weight in zip(edges, weights))
        reverse = sum(weight * (assignment[j] == 0 and assignment[i] == 1)
                      for (i, j), weight in zip(edges, weights))
        assert load == forward + reverse
        totals.append(z**load)
    lhs = (sum(totals) / len(totals))**bound
    one_copy = 1 + Fraction(2, colors**2) * (z**bound - 1)
    assert lhs <= one_copy**len(copies)


if __name__ == "__main__":
    schedule_checks()
    graphs = list(product(range(2), repeat=6))
    graphs.extend([(3, 1, 2, 0, 0, 3), (4, 0, 0, 0, 0, 4), (1, 3, 0, 2, 0, 1)])
    for weights in graphs:
        for colors in (2, 3):
            check_graph(weights, colors)
    print(f"Exact moment inequalities tested on {len(graphs)} labelled graphs at two color counts.")
