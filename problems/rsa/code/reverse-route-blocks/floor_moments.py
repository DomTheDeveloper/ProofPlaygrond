#!/usr/bin/env python3
"""Exact floor moments by Euclidean reciprocity. By Dom the Developer.
Integer-lattice aggregation only; this does not select factors of a product.
"""
from dataclasses import dataclass

@dataclass
class Work:
    euclidean_rounds: int = 0
    divisions: int = 0
    peak_stack_frames: int = 0

def floor_moments(n, modulus, slope, offset, work=None):
    """Return sum(f_i), sum(i*f_i), sum(f_i**2), f_i=(slope*i+offset)//modulus.
    Accepts signed slope/offset, n>=0, modulus>0. Never enumerates the n terms.
    """
    if n < 0 or modulus <= 0:
        raise ValueError('n >= 0 and modulus > 0 required')
    stack = []
    while True:
        qa, a = divmod(slope, modulus)
        qb, b = divmod(offset, modulus)
        stack.append(('reduce', n, qa, qb))
        if work is not None:
            work.divisions += 2
            work.peak_stack_frames = max(work.peak_stack_frames, len(stack))
        if n == 0 or a == 0:
            F = G = H = 0
            break
        height, remainder = divmod(a*n+b, modulus)
        if work is not None:
            work.divisions += 1
        if height == 0:
            F = G = H = 0
            break
        stack.append(('transpose', n, height, 0))
        if work is not None:
            work.euclidean_rounds += 1
            work.peak_stack_frames = max(work.peak_stack_frames, len(stack))
        n, modulus, slope, offset = height, a, modulus, remainder
    for kind, n, x, y in reversed(stack):
        if kind == 'transpose':
            numerator = (2*n-1)*F-H
            if numerator % 2:
                raise ArithmeticError('Broken integer reciprocity invariant')
            F, G, H = F, numerator//2, (2*x-1)*F-2*G
        else:
            I1 = n*(n-1)//2
            I2 = n*(n-1)*(2*n-1)//6
            F, G, H = (F+x*I1+y*n,
                       G+x*I2+y*I1,
                       H+x*x*I2+2*x*y*I1+y*y*n+2*x*G+2*y*F)
    return F, G, H

def rectangle_moments(modulus, offset, slope, left, right, low, high, work=None):
    """Return count and sum(u) for l<=u<r, low<=(offset+slope*u)%M<high."""
    if modulus <= 0 or right < left or not 0 <= low <= high <= modulus:
        raise ValueError('Positive modulus and ordered half-open intervals required')
    n = right-left
    if n == 0 or low == high:
        return 0, 0
    if low == 0 and high == modulus:
        return n, n*(left+right-1)//2
    slope %= modulus
    shifted = (offset+slope*left) % modulus
    F1, G1, _ = floor_moments(n, modulus, slope, shifted+modulus-low, work)
    F2, G2, _ = floor_moments(n, modulus, slope, shifted+modulus-high, work)
    count = F1-F2
    return count, left*count+G1-G2

def unique_rectangle_point(modulus, offset, slope, left, right, low, high, work=None):
    """Recover a singleton candidate by its first moment; no factor claim."""
    count, total = rectangle_moments(modulus, offset, slope, left, right, low, high, work)
    if count == 0:
        return None
    if count != 1:
        raise ValueError('The rectangle contains more than one candidate')
    value = (offset+slope*total) % modulus
    if not left <= total < right or not low <= value < high:
        raise ArithmeticError('Unique-point certificate failed')
    return total, value
