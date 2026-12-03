"""Read 'bits q p' fixture lines from stdin. Only n is passed into the solvers."""

from collections import defaultdict
from math import log2
from random import Random
from statistics import median
import sys
from time import perf_counter

from sympy import nextprime

from lattice_window import certified_width_bits
from geometry import factor_interval, tile_size, center_wheel_bound, search_tiles, modular_box_witness


def audit_large(lines):
    stats = defaultdict(list)
    for line in lines:
        bits, q, p = map(int, line.split())
        n = p * q
        assert bits == n.bit_length()
        lower, upper = factor_interval(n)
        assert lower <= q <= upper
        step = tile_size(n, lower)
        tiles = (upper - lower + step) // step
        survivors, divisor = center_wheel_bound(n, lower)
        assert divisor is None and survivors > 0
        prefix = bits // 2 - (lower ^ upper).bit_length()
        k = certified_width_bits(n, lower, 4)
        lattice_tiles = ((upper - lower) >> k) + 1
        # Check a local modular witness in the first public lattice tile.
        a, b = lower, lower + (1 << k) - 1
        modulus = (1 << k) - 1
        x, y = modular_box_witness(n, a, b, modulus)
        assert a <= x <= b and (n + b - 1) // b <= y <= n // a
        assert (x*y - n) % modulus == 0
        hit, _, _ = search_tiles(n, 256)
        if hit is not None:
            assert hit == q
        stats[bits].append((prefix, log2(tiles), log2(survivors), log2(lattice_tiles), int(hit is not None)))
    for bits, rows in stats.items():
        print(bits, "median prefix, log2 tangent tiles, log2 wheel bound, log2 9D tiles, capped hits",
              *(round(median(column), 2) for column in list(zip(*rows))[:-1]), sum(row[-1] for row in rows), flush=True)


def benchmark_small():
    rng = Random(20261203)
    for bits in (16, 24, 32, 40, 48, 56, 64):
        times, visited = [], []
        for _ in range(5):
            m = bits // 2
            while True:
                q, p = sorted(int(nextprime((1 << (m - 1)) | rng.getrandbits(m - 1)))
                              for _ in range(2))
                n = p * q
                if q != p and p.bit_length() == m and n.bit_length() == bits:
                    break
            start = perf_counter()
            divisor, count, _ = search_tiles(n, 10_000_000)
            times.append(perf_counter() - start)
            visited.append(count)
            assert divisor == q
        print(bits, "median tiles", median(visited),
              "median ms", round(1000 * median(times), 2), flush=True)


if __name__ == "__main__":
    audit_large(sys.stdin)
    benchmark_small()
