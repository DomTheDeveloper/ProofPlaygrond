"""Replay the complete least-prime-653 A245211 certificate."""

import multiprocessing as mp
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_fixed_points as rational
import search_fixed_points as integer


def search_tasks():
    # The a=1 layer is deliberately split because two exact engines both
    # place its forced prime 1307, but a few tails still have large searches.
    exp1 = [(1, 2, lo, min(lo + 1000, 23_614))
            for lo in range(0, 23_614, 1000)]
    return exp1 + [(a, a + 1, 0, None) for a in range(2, 653)]


def integer_worker(task):
    a, b, lo, hi = task
    return integer.examine(653, a_min=a, a_max=b,
                           tail_min=lo, tail_max=hi)


def rational_worker(task):
    a, b, lo, hi = task
    return rational.verify(653, a_min=a, a_max=b,
                           tail_min=lo, tail_max=hi)


def main():
    tasks = search_tasks()
    workers = min(24, mp.cpu_count() or 1)
    with mp.Pool(workers) as pool:
        integer_results = pool.map(integer_worker, tasks)
    with mp.Pool(workers) as pool:
        rational_results = pool.map(rational_worker, tasks)

    integer_patterns = sum(p for p, _, _ in integer_results)
    search_nodes = sum(n for _, n, _ in integer_results)
    integer_hits = [hit for _, _, hits in integer_results for hit in hits]
    rational_patterns = sum(p for p, _ in rational_results)
    rational_hits = [hit for _, hits in rational_results for hit in hits]

    assert integer_patterns == rational_patterns == 46_577
    assert search_nodes == 7_723_968
    assert integer_hits == rational_hits == []
    print(653, integer_patterns, search_nodes, integer_hits,
          rational_patterns, rational_hits)
    print("Every exponent pattern is excluded at least prime 653.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the certificate with assertions enabled.")
    main()
