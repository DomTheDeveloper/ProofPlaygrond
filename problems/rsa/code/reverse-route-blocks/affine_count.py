#!/usr/bin/env python3
"""Exact compressed counting in an affine modular graph.

Public byline: Dom the Developer.

This is an arbitrary-precision mathematical counting primitive. It receives
the affine graph and a rectangle, not an integer factorization target.
The floor-sum reduction is the classical Euclidean lattice-counting method.
"""
from dataclasses import dataclass


@dataclass
class Work:
    floor_sum_calls: int = 0
    euclidean_rounds: int = 0
    euclidean_swaps: int = 0
    integer_divmods: int = 0
    rectangle_calls: int = 0
    bisection_steps: int = 0


def floor_sum(n: int, m: int, a: int, b: int, work: Work | None = None) -> int:
    """Return sum((a*i+b)//m for i in range(n)), without enumerating i.

    n >= 0 and m > 0; a and b may be signed. Integer division is floor
    division. Python's arbitrary-precision integers make this exact.
    """
    if n < 0 or m <= 0:
        raise ValueError('Require n >= 0 and m > 0')
    if work is not None:
        work.floor_sum_calls += 1
    total = 0
    while n:
        if work is not None:
            work.euclidean_rounds += 1
            work.integer_divmods += 2
        qa, a = divmod(a, m)
        qb, b = divmod(b, m)
        total += qa * (n * (n - 1) // 2) + qb * n
        height, remainder = divmod(a * n + b, m)
        if work is not None:
            work.integer_divmods += 1
        if height == 0:
            break
        # Transpose the finite lattice region and reverse its row order.
        # a is positive here: otherwise 0 <= b < m would force height=0.
        n, m, a, b = height, a, m, remainder
        if work is not None:
            work.euclidean_swaps += 1
    return total


def rectangle_count(M: int, A: int, B: int,
                    left: int, right: int, low: int, high: int,
                    work: Work | None = None) -> int:
    """Count left <= u < right with low <= (A+B*u) % M < high.

    A, B, left and right may be signed. Require M > 0, left <= right,
    and 0 <= low <= high <= M. The canonical one-period model additionally
    restricts 0 <= left <= right <= M, but correctness does not need it.
    """
    if M <= 0 or left > right or not 0 <= low <= high <= M:
        raise ValueError('Invalid modulus or rectangle')
    if work is not None:
        work.rectangle_calls += 1
    n = right - left
    if n == 0 or low == high:
        return 0
    if low == 0 and high == M:
        return n
    # Reduction bounds intermediate coefficients without changing residues.
    a = B % M
    b = (A + a * left) % M
    return (floor_sum(n, M, a, b + M - low, work)
            - floor_sum(n, M, a, b + M - high, work))


def first_witness(M: int, A: int, B: int,
                  left: int, right: int, low: int, high: int,
                  work: Work | None = None) -> tuple[int, int] | None:
    """Return the least qualifying u and its residue, or None if empty.

    Exact count-guided bisection needs at most ceil(log2(right-left))
    iterations after the initial nonemptiness count.
    """
    if rectangle_count(M, A, B, left, right, low, high, work) == 0:
        return None
    while right - left > 1:
        middle = (left + right) // 2
        if work is not None:
            work.bisection_steps += 1
        if rectangle_count(M, A, B, left, middle, low, high, work):
            right = middle
        else:
            left = middle
    return left, (A + B * left) % M
