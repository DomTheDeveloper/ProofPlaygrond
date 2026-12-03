"""Exact distances and work on the finite directed graph in the note."""
from collections import Counter, deque
from math import gcd, isqrt, sqrt
from statistics import fmean, median
import numpy as np

from .data import products, write_rows

MOVES = ("+1", "-1", "double", "halve", "root", "square", "gcd")


def successors(x, n):
    return (x+1, x-1, 2*x, x//2, isqrt(x), x*x, gcd(x, n))


def target_distances(n, targets):
    """Record true minimum distances to both labelled vertices."""
    distances = {n: 0}
    queue = deque([n])
    missing = set(targets)
    while missing:
        x = queue.popleft()
        missing.discard(x)
        for y in successors(x, n):
            if 1 <= y <= 4*n and y not in distances:
                distances[y] = distances[x] + 1
                queue.append(y)
    return [distances[t] for t in targets]


def blind_work(n):
    """Only N enters the stopping test. Work counts popped distinct vertices."""
    queue = deque([(n, 0)])
    seen = {n}
    cap = 4*n
    work = 0
    while queue:
        x, depth = queue.popleft()
        work += 1
        if 1 < x < n and n % x == 0:
            return depth, work
        for y in successors(x, n):
            if 1 <= y <= cap and y not in seen:
                seen.add(y)
                queue.append((y, depth+1))
    raise ValueError("no proper divisor visited")


def shortest_families(n, p, q):
    """Count all shortest operation words to either factor, retaining tied edges.

    A root counts as an anchor only when that edge lands on one of the three
    specified roots. The low bit records any root, the high bit an anchor.
    """
    anchors = {isqrt(n), isqrt(2*n), isqrt(isqrt(n))}
    dist = {n: 0}
    frontier = {n: Counter({0: 1})}
    depth = 0
    while p not in frontier and q not in frontier:
        depth += 1
        next_layer = {}
        for x, paths in frontier.items():
            for op, y in zip(MOVES, successors(x, n)):
                if not 1 <= y <= 4*n or dist.get(y, depth) < depth:
                    continue
                dist[y] = depth
                flags = (3 if y in anchors else 1) if op == "root" else 0
                counts = next_layer.setdefault(y, Counter())
                for old, count in paths.items():
                    counts[old | flags] += count
        frontier = next_layer
    all_paths = frontier.get(q, Counter()) + frontier.get(p, Counter())
    return dict(N=n, p=p, q=q, steps=depth, words=sum(all_paths.values()),
                without_root=all_paths[0], other_root=all_paths[1],
                with_anchor=all_paths[3])


def run_routes(out):
    small = products(5000)
    distances = []
    for n, p, q in small[:300]:
        dq, dp = target_distances(n, (q, p))
        distances.append(dict(N=n, p=p, q=q, steps_q=dq, steps_p=dp))
    write_rows(out / "first-300.csv", distances)

    routes = [shortest_families(n,p,q) for n,p,q in small]
    for row in routes:
        n, p, q = row["N"], row["p"], row["q"]
        assert blind_work(n)[0] == row["steps"]
        if q == 2:
            assert n//2 == p
        if q == 3:
            assert gcd(n//2-1, n) == q
    assert next(r["steps"] for r in routes if r["N"] == 371) == 4
    write_rows(out / "shortest-routes.csv", routes)
    balanced = []
    for n, p, q in products(4_000_000, balanced=True):
        depth, work = blind_work(n)
        balanced.append(dict(N=n, p=p, q=q, steps=depth, popped=work))
    write_rows(out / "blind-work.csv", balanced)
    # Equal weight per input, OLS with intercept in log space.
    xx = np.log([r["N"] for r in balanced])
    yy = np.log([r["popped"] for r in balanced])
    slope, intercept = np.polyfit(xx, yy, 1)
    rsq = 1 - np.sum((yy - slope*xx - intercept)**2) / np.sum((yy - yy.mean())**2)
    # Six fixed, half-open bins. The balanced endpoint is 1-1/sqrt(2).
    bands = []
    for i in range(6):
        group = [r for r in balanced if i <= 20*(1-r["q"]/sqrt(r["N"])) < i+1]
        bands.append(dict(low_pct=5*i, high_pct=5*(i+1), pairs=len(group),
                          mean_steps=fmean(r["steps"] for r in group)))
    write_rows(out / "balance-bins.csv", bands)
    counts = Counter(r["q"] if r["q"] <= 3 else "larger" for r in routes)
    rest = [r for r in routes if r["q"] >= 5]
    return {
        "first_300_last_N": distances[-1]["N"],
        "max_steps_q": max(r["steps_q"] for r in distances),
        "max_steps_p": max(r["steps_p"] for r in distances),
        "small_pairs": len(small), "q2": counts[2], "q3": counts[3], "q_ge_5": counts["larger"],
        "q2_halving_optimal": sum(r["q"] == 2 and r["steps"] == 1 for r in routes),
        # On these groups the named word is known to lead to a factor. It
        # is the only optimal word exactly when its depth wins and words=1.
        "q2_only_halving": sum(r["q"] == 2 and r["steps"] == 1 and r["words"] == 1 for r in routes),
        "q3_only_three_step_word": sum(r["q"] == 3 and r["steps"] == 3 and r["words"] == 1 for r in routes),
        "q3_three_steps_optimal": sum(r["q"] == 3 and r["steps"] == 3 for r in routes),
        "q_ge_5_all_anchor": sum(r["words"] == r["with_anchor"] for r in rest),
        "q_ge_5_any_anchor": sum(r["with_anchor"] > 0 for r in rest),
        "q_ge_5_no_root_possible_at_optimum": sum(r["without_root"] == r["words"] for r in rest),
        "q_ge_5_some_root_free_optimum": sum(r["without_root"] > 0 for r in rest),
        "balanced_pairs": len(balanced), "max_N": balanced[-1]["N"],
        "median_popped": median(r["popped"] for r in balanced),
        "largest_work_input": max(balanced,key=lambda r:r["popped"]),
        "work_exponent": float(slope), "log_intercept": float(intercept), "log_r_squared": float(rsq),
        "balance_bins": bands,
    }
