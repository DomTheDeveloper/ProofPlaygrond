"""Enumerate local independent sets and spanning trees of the ten example graphs."""
from collections import Counter
from itertools import combinations


def cycle(n):
    return [(v, (v+1) % n) for v in range(n)]


def graph_profile(n, edges):
    edges = sorted({tuple(sorted(edge)) for edge in edges})
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    local = []
    for nearby in neighbors:
        largest = max(k for k in range(len(nearby)+1) for subset in combinations(nearby, k)
                      if all(b not in neighbors[a] for a, b in combinations(subset, 2)))
        local.append(largest)

    histogram = Counter()
    for candidate in combinations(edges, n-1):
        tree = [[] for _ in range(n)]
        for a, b in candidate:
            tree[a].append(b)
            tree[b].append(a)
        stack, reached = [0], {0}
        while stack:
            for v in tree[stack.pop()]:
                if v not in reached:
                    stack.append(v)
                    reached.add(v)
        if len(reached) == n:
            histogram[sum(len(adjacent) == 1 for adjacent in tree)] += 1
    return local, histogram


if __name__ == "__main__":
    graphs = [
        (2, [(0, 1)]), (5, [(i, i+1) for i in range(4)]),
        (3, cycle(3)), (4, cycle(4)), (6, cycle(6)),
        (6, [(0, i) for i in range(1, 6)]), (5, combinations(range(5), 2)),
        (5, [(i, j) for i in range(2) for j in range(2, 5)]),
        (6, [(i, j) for i in range(3) for j in range(3, 6)]),
        (5, cycle(4) + [(0, 4), (1, 4)]),
    ]
    for n, edges in graphs:
        local, histogram = graph_profile(n, edges)
        assert n * (max(histogram)+2) >= 2 * sum(local)
        print(f"n={n}, local={local}, leaf-count histogram={dict(sorted(histogram.items()))}")
