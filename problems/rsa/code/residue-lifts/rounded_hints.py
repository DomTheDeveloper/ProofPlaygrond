"""Certified integer intervals from supplied rounded factor hints.

This module does not compute a hint from N. It decodes an externally supplied
integer estimate of floor((alpha*p**degree + beta*q**degree)**(1/degree)),
where p>q>=1 and p*q=N, together with a certified absolute integer error.
Every comparison uses exact integer arithmetic; no floating-point roots occur.
"""
from __future__ import annotations
from math import isqrt


def _validate(alpha: int, beta: int, degree: int) -> None:
    if not all(isinstance(v, int) for v in (alpha, beta, degree)):
        raise TypeError("weights and degree must be integers")
    if degree < 1 or alpha < 1:
        raise ValueError("degree and alpha must be positive")
    if beta >= 0 and alpha <= beta:
        raise ValueError("positive family requires alpha > beta >= 0")
    if beta < 0 and alpha < -beta:
        raise ValueError("negative family requires alpha >= abs(beta)")


def floor_root(value: int, degree: int) -> int:
    """Exact integer floor of a nonnegative integer's positive degree-th root."""
    if value < 0 or degree < 1:
        raise ValueError("nonnegative value and positive degree required")
    if degree == 1:
        return value
    if degree == 2:
        return isqrt(value)
    lo, hi = 0, 1 << ((value.bit_length() + degree - 1)//degree)
    while lo < hi:
        mid = (lo + hi + 1)//2
        if mid**degree <= value:
            lo = mid
        else:
            hi = mid - 1
    return lo


def candidate_bound(error: int = 0, *, alpha: int = 1, beta: int = -1,
                    degree: int = 2, stride: int = 1) -> int:
    """Proved upper bound on all integer candidates in the certified interval.

    For positive beta the derivative lower bound is
      c=(alpha-beta)/(alpha+beta)**((degree-1)/degree).
    For negative beta the bound c=alpha**(1/degree) is sufficient.
    If a residue class modulo stride is certified, the bound is
    ceil((2*error+1)/(stride*c)), calculated without a real root.
    """
    _validate(alpha, beta, degree)
    if not isinstance(error, int) or error < 0:
        raise ValueError("error must be a nonnegative integer")
    if not isinstance(stride,int) or stride < 1:
        raise ValueError("stride must be a positive integer")
    width = 2*error + 1
    if beta >= 0:
        multiplier = (stride*(alpha-beta))**degree
        target = width**degree * (alpha+beta)**(degree-1)
    else:
        multiplier = stride**degree*alpha
        target = width**degree
    lo, hi = 1, 1
    while hi**degree*multiplier < target:
        hi *= 2
    while lo < hi:
        mid = (lo+hi)//2
        if mid**degree*multiplier >= target:
            hi = mid
        else:
            lo = mid+1
    return lo


def rounded_hint_interval_bisect(N: int, estimate: int, error: int = 0, *,
                                alpha: int = 1, beta: int = -1,
                                degree: int = 2) -> tuple[int, int]:
    """Independent monotone integer-bisection reference for the decoder.

    The promise is |estimate - floor(F_N(p))| <= error. An empty interval has
    L>U. Endpoints include every integer x>sqrt(N), x<=N satisfying
       estimate-error <= F_N(x) < estimate+error+1.
    The right endpoint is strict before conversion to inclusive integer bounds.
    These endpoints do not claim that every candidate divides N.
    """
    _validate(alpha, beta, degree)
    if not isinstance(N, int) or N < 2:
        raise ValueError("N must be an integer at least 2")
    if not isinstance(estimate, int):
        raise TypeError("estimate must be an integer")
    if not isinstance(error, int) or error < 0:
        raise ValueError("error must be a nonnegative integer")
    first = isqrt(N)+1
    Nk = N**degree

    def first_at_least(threshold: int) -> int:
        if threshold <= 0:
            return first
        threshold_k = threshold**degree
        lo, hi = first, N+1
        while lo < hi:
            x = (lo+hi)//2
            xk = x**degree
            if alpha*xk*xk+beta*Nk >= threshold_k*xk:
                hi = x
            else:
                lo = x+1
        return lo

    return (first_at_least(estimate-error),
            first_at_least(estimate+error+1)-1)


def rounded_hint_interval(N: int, estimate: int, error: int = 0, *,
                          alpha: int = 1, beta: int = -1,
                          degree: int = 2) -> tuple[int, int]:
    """Inclusive interval of every compatible integer x>sqrt(N), x<=N.

    Use exact inverse endpoints rather than binary-searching the factor range.
    Let t be an endpoint and z=x**degree. The inverse obeys
        alpha*z*z - t**degree*z + beta*N**degree = 0.
    Taking isqrt of its discriminant and then integer division computes the
    exact floor of the larger z-root. An integer degree-th root and one exact
    equality check produce the ceiling of the larger x-root. For degree=2,
    each endpoint uses two isqrt calls and a constant number of big-int ops.
    """
    _validate(alpha, beta, degree)
    if not isinstance(N, int) or N < 2:
        raise ValueError("N must be an integer at least 2")
    if not isinstance(estimate, int):
        raise TypeError("estimate must be an integer")
    if not isinstance(error, int) or error < 0:
        raise ValueError("error must be a nonnegative integer")
    first=isqrt(N)+1
    Nk=N**degree
    minimum_squared=(alpha+beta)**2*Nk

    def first_at_least(t):
        if t<=0:
            return first
        tk=t**degree
        if tk*tk <= minimum_squared:
            return first
        discriminant=tk*tk-4*alpha*beta*Nk
        z_floor=(tk+isqrt(discriminant))//(2*alpha)
        x_floor=floor_root(z_floor,degree)
        xk=x_floor**degree
        exact=(alpha*xk*xk+beta*Nk==tk*xk)
        ceiling=x_floor if exact else x_floor+1
        return min(N+1,max(first,ceiling))

    return (first_at_least(estimate-error),
            first_at_least(estimate+error+1)-1)


def recover_unique_pair(N: int, hint: int, *, alpha: int = 1, beta: int = -1,
                        degree: int = 2, odd_only: bool = False) -> tuple[int, int] | None:
    """Decode an exact hint in a family with at most one integer candidate.

    Return the verified larger/smaller positive integer pair, or None if the
    supplied hint is inconsistent. No primality is claimed. This function
    requires the proved one-candidate criterion; use rounded_hint_interval
    directly for other coefficients or uncertain hints.
    """
    stride=2 if odd_only else 1
    if odd_only and N%2==0:
        raise ValueError("odd-only recovery requires odd N")
    if candidate_bound(alpha=alpha,beta=beta,degree=degree,stride=stride) != 1:
        raise ValueError("this family does not meet the one-candidate criterion")
    lo, hi = rounded_hint_interval(N,hint,alpha=alpha,beta=beta,degree=degree)
    if odd_only:
        lo+=(1-lo)%2
    if lo>hi or lo+stride<=hi or N % lo:
        return None
    p, q = lo, N//lo
    if not p > q >= 1:
        return None
    if floor_root(alpha*p**degree+beta*q**degree,degree) != hint:
        return None
    return p, q
