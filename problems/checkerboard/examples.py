"""Count all no-three-in-line subsets on either color of a small board."""
from collections import Counter
from itertools import combinations, product


def determinant(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def size_profile(order, color, principal_only=False):
    points = [p for p in product(range(order), repeat=2) if sum(p) % 2 == color]
    conflicts = [[] for _ in points]
    for i, j, k in combinations(range(len(points)), 3):
        a, b, c = points[i], points[j], points[k]
        dx, dy = a[0] - b[0], a[1] - b[1]
        principal = dx == 0 or dy == 0 or abs(dx) == abs(dy)
        if determinant(a, b, c) == 0 and (principal or not principal_only):
            conflicts[k].append((1 << i) | (1 << j))

    counts = Counter()
    def visit(index, selected):
        if index == len(points):
            counts[selected.bit_count()] += 1
            return
        visit(index + 1, selected)
        if all(selected & pair != pair for pair in conflicts[index]):
            visit(index + 1, selected | (1 << index))

    visit(0, 0)
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    for order in range(3, 7):
        for color in (0, 1):
            profile = size_profile(order, color)
            if order == 6:
                assert max(profile) == 8
            print(f"n={order} color={color} sizes={profile}")
    print("Six-board, principal directions only:", size_profile(6, 0, True))
