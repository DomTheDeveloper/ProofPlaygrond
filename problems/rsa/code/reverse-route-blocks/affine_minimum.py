#!/usr/bin/env python3
"""Direct minimum-residue extraction from an affine modular interval.

Public byline: Dom the Developer.
This accepts an affine graph, not an integer-factorization target.
"""
from dataclasses import dataclass
from math import gcd


@dataclass
class MinimumWork:
    descent_rounds: int = 0
    reflections: int = 0
    modulus_descents: int = 0
    gcd_calls: int = 0
    inverse_calls: int = 0


def minimum_residue(n: int, m: int, a: int, b: int,
                    work: MinimumWork | None = None) -> int:
    """Return min((a*i+b) % m for i in range(n)) without enumeration.

    Require n > 0 and m > 0. Reflection ensures that each nonterminal
    descent reduces the modulus to at most half its previous value.
    """
    if n <= 0 or m <= 0:
        raise ValueError('Require a nonempty interval and positive modulus')
    a %= m
    b %= m
    best = m
    while True:
        if work is not None:
            work.descent_rounds += 1
        if 2*a > m:
            b = (b + a*(n-1)) % m
            a = m-a
            if work is not None:
                work.reflections += 1
        best = min(best,b)
        if best == 0 or a == 0:
            return best
        q = (a*(n-1)+b)//m
        if q == 0:
            return best
        # Wrap j=1..q has residue (b-m*j) mod a.
        n,m,a,b = q,a,(-m)%a,(b-m)%a
        if work is not None:
            work.modulus_descents += 1


def minimum_witness(n: int, m: int, a: int, b: int,
                    work: MinimumWork | None = None) -> tuple[int,int]:
    """Return the first index attaining the minimum residue and its value.

    Existence of the minimum ensures that the solved congruence has its
    least nonnegative representative in the original interval.
    """
    value=minimum_residue(n,m,a,b,work)
    a%=m
    b%=m
    g=gcd(a,m)
    if work is not None:
        work.gcd_calls+=1
    period=m//g
    if period==1:
        return 0,value
    if work is not None:
        work.inverse_calls+=1
    index=(((value-b)//g)*pow(a//g,-1,period))%period
    return index,value


def rectangle_witness(M: int, A: int, B: int,
                      left: int, right: int, low: int, high: int,
                      work: MinimumWork | None = None) -> tuple[int,int] | None:
    """Return a deterministic rectangle witness, or None if empty.

    Selection minimizes the shifted residue, then the index attaining it.
    It need not minimize u among all qualifying rectangle points.
    """
    if M<=0 or left>right or not 0<=low<=high<=M:
        raise ValueError('Invalid modulus or rectangle')
    if left==right or low==high:
        return None
    index,value=minimum_witness(right-left,M,B,A+B*left-low,work)
    if value>=high-low:
        return None
    u=left+index
    return u,(A+B*u)%M


def first_rectangle_witness(M: int, A: int, B: int,
                            left: int, right: int, low: int, high: int,
                            work: MinimumWork | None = None) -> tuple[int,int] | None:
    """Return the least qualifying u directly, without count bisection.

    Divide out gcd(B,M), invert the remaining unit slope, and minimize the
    cyclic displacement from left over the reachable vertical interval.
    """
    if M<=0 or left>right or not 0<=low<=high<=M:
        raise ValueError('Invalid modulus or rectangle')
    if left==right or low==high:
        return None
    A%=M
    B%=M
    g=gcd(B,M)
    if work is not None:
        work.gcd_calls+=1
    residue=A%g
    jlo=(low-residue+g-1)//g
    jhi=(high-residue+g-1)//g
    if jlo==jhi:
        return None
    period=M//g
    if period==1:
        return left,A
    inverse=pow(B//g,-1,period)
    if work is not None:
        work.inverse_calls+=1
    offset=(A-residue)//g
    z=minimum_residue(jhi-jlo,period,inverse,
                      inverse*(jlo-offset)-left,work)
    if z>=right-left:
        return None
    u=left+z
    return u,(A+B*u)%M
