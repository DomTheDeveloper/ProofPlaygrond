"""Benchmark the bounded inverse against scanning the same prime interval."""

from bisect import bisect_left, bisect_right
from math import isqrt
from random import Random
from statistics import median
from time import perf_counter_ns
import gc
import tracemalloc

from sawtooth_inverse import SawtoothIndex


def scan_index(n, primes):
    start = bisect_left(primes, (n + primes[-1] - 1) // primes[-1])
    stop = bisect_right(primes, isqrt(n))
    j = next(j for j in range(start, stop) if n % primes[j] == 0)
    k = bisect_left(primes, n // primes[j])
    return k * (k - 1) // 2 + j + 1


def benchmark(cap, queries=2048):
    start = perf_counter_ns()
    table = SawtoothIndex(cap)
    build_ns = perf_counter_ns() - start
    primes = table.primes
    rng = Random(342)
    tree_ns, scan_ns = [], []
    for _ in range(queries):
        a, b = sorted(rng.sample(range(len(primes)), 2), reverse=True)
        n = primes[a] * primes[b]
        expected = a * (a - 1) // 2 + b + 1
        start = perf_counter_ns()
        result = table.index(n)
        tree_ns.append(perf_counter_ns() - start)
        assert result == expected
        start = perf_counter_ns()
        result = scan_index(n, primes)
        scan_ns.append(perf_counter_ns() - start)
        assert result == expected

    # Measure Python allocations in a separate build so tracing does not
    # distort the timings. Imports and interpreter memory are excluded.
    count = len(primes)
    del table, primes
    gc.collect()
    tracemalloc.start()
    table = SawtoothIndex(cap)
    retained, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    print(count, cap, f"{build_ns / 1e6:.2f}", f"{median(tree_ns) / 1e3:.2f}",
          f"{median(scan_ns) / 1e3:.2f}", f"{(build_ns + sum(tree_ns)) / queries / 1e3:.2f}",
          f"{(build_ns + tree_ns[0]) / 1e6:.2f}", f"{retained / 2**20:.2f}", f"{peak / 2**20:.2f}")


if __name__ == "__main__":
    print("primes cap build_ms median_tree_us median_scan_us amortized_tree_us first_tree_ms retained_MiB peak_MiB")
    for prime_cap in (8161, 84017, 821641):
        benchmark(prime_cap)
