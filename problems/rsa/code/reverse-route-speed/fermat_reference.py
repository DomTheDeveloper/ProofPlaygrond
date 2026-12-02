"""Classical parity-only Fermat control, by Dom the Developer.

Uses the same finite N-only bounds as factor_pair, without a residue table.
No work counters are updated inside the timed loop.
"""
from math import isqrt
from factor_pair import _bounds


def solve(N, stats=None):
    low, high, x, stop = _bounds(N)
    parity = ((N + 1) >> 1) & 1
    x += (parity - x) & 1
    first = x
    delta = x * x - N
    while x <= stop:
        y = isqrt(delta)
        if y * y == delta:
            p, q = x + y, x - y
            if low <= q <= p <= high and p * q == N:
                if stats is not None:
                    stats.update(square_tests=(x - first) // 2 + 1,
                                 terminal_midpoint=x, exact_product_checks=1)
                return p, q
        delta += 4 * x + 4
        x += 2
    if stats is not None:
        stats.update(square_tests=max(0, (stop - first) // 2 + 1),
                     terminal_midpoint=None, exact_product_checks=0)
    return None
