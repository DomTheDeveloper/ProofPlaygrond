"""Decode one bounded-denominator factor-ratio approximation from a semiprime."""
import argparse
import json
from math import gcd, isqrt


def cube_root(n):
    """Floor cube root by integer Newton iteration."""
    if n < 0:
        raise ValueError("the radicand must be nonnegative")
    if n < 2:
        return n
    x = 1 << ((n.bit_length()+2)//3)
    while True:
        y = (2*x + n//(x*x))//3
        if y >= x:
            return x
        x = y


def nearest_bounded(u, v, cap):
    """Closest b/a to u/v with denominator at most cap; ties choose the lower endpoint."""
    if u < 0 or v <= 0 or cap < 1:
        raise ValueError("expected a nonnegative rational and a positive denominator cap")
    left_b, left_a = u//v, 1
    right_b, right_a = left_b+1, 1
    left_slack = u - v*left_b
    right_slack = v - left_slack
    while left_slack and right_slack and left_a+right_a <= cap:
        if left_slack >= right_slack:
            step = min(left_slack//right_slack,(cap-left_a)//right_a)
            left_b += step*right_b
            left_a += step*right_a
            left_slack -= step*right_slack
        else:
            step = min(right_slack//left_slack,(cap-right_a)//left_a)
            right_b += step*left_b
            right_a += step*left_a
            right_slack -= step*left_slack
    if left_slack*right_a <= right_slack*left_a:
        return left_b, left_a
    return right_b, right_a


def parameters(n):
    if n < 16:
        raise ValueError("expected a product with at least five bits")
    k = n.bit_length()
    q0 = (1 << ((k-1)//2)) if k%2 else (3 << (k//2-2))
    cap = isqrt(cube_root(q0))
    b, a = nearest_bounded(n,q0*q0,cap)
    return q0, cap, a, b


def select(n):
    """Return public parameters and the result of one exact weighted checkpoint."""
    q0, cap, a, b = parameters(n)
    m = a*b
    x = 1+isqrt(4*m*n-1)
    residual = x*x-4*m*n
    y = isqrt(residual)
    factors = None
    if y*y == residual and (x+y)%2 == 0:
        g = gcd((x+y)//2,n)
        if 1 < g < n and n%g == 0:
            factors = sorted((g,n//g))
    return dict(Q=q0, cap=cap, a=a, b=b, m=m, x=x, residual=residual, factors=factors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int)
    args = parser.parse_args()
    print(json.dumps(select(args.N)))
