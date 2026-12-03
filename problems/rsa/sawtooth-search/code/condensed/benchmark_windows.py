"""Benchmarks with supplied high bits. Read seeded fixtures on standard input."""

from collections import Counter, defaultdict
from math import isqrt
from statistics import median
import sys
from time import perf_counter

from lattice_window import recover_window
from tangent_window import tangent_window


def audit_small():
    count = 0
    for n in range(4, 2049):
        root = isqrt(n)
        for lower in range(max(2, root - 8), root + 1):
            for upper in range(lower, min(root, lower + 4) + 1):
                expected = [d for d in range(lower, upper + 1) if n % d == 0]
                found, centers = tangent_window(n, lower, upper, max_centers=10000)
                assert found == expected
                if 4*n*(upper - lower)**3 < lower**3:
                    assert centers <= 1
                count += 1
    return count


def benchmark(lines):
    samples, times = Counter(), defaultdict(list)
    for line in lines:
        bits, q, p = map(int, line.split())
        samples[bits] += 1
        n = p * q
        assert n.bit_length() == bits and 1 < q < p
        for k in (16, bits // 6 - 1):
            width = 1 << k
            lower = q // width * width
            upper = lower + width - 1
            assert 4*n*(width - 1)**3 < lower**3 and upper <= isqrt(n)
            start = perf_counter()
            factors, centers = tangent_window(n, lower, upper)
            times[bits, "tangent", k].append(perf_counter() - start)
            assert factors == [q] and centers == 1
            assert tangent_window(n, lower - width, lower - 1)[0] == []
        for multiplicity, limit in ((2, 3), (4, 1)):
            if samples[bits] > limit:
                continue
            dimension = 2 * multiplicity + 1
            k = bits * multiplicity // (2 * dimension) - 4
            width = 1 << k
            lower = q // width * width
            start = perf_counter()
            factors = recover_window(n, lower, width, multiplicity)
            times[bits, f"LLL-{dimension}", k].append(perf_counter() - start)
            assert factors == [q]
            if samples[bits] == 1 and bits == 512:
                assert recover_window(n, lower - width, width, multiplicity) == []
    for (bits, method, k), values in sorted(times.items()):
        print(bits, method, "unknown bits", k, "count", len(values),
              "median ms", round(median(values) * 1000, 4))


if __name__ == "__main__":
    benchmark(sys.stdin)
    print("exhaustive small windows", audit_small())
