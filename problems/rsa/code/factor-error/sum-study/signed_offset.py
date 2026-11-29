"""Read a signed half-sum error when it fits in a literal power of two."""
from math import isqrt
from dataclasses import dataclass


@dataclass
class Reading:
    offset: int
    half_sum: int
    p: int
    q: int


def read_offset(n: int, guess: int) -> Reading | None:
    """A verified reading, guaranteed if N=pq and |(p+q)/2-guess|<=floor(log2 N).

    The guarantee is for two distinct odd primes and an integer guess for their
    half-sum. A missing reading gives no direction.
    """
    if n<3 or n%2==0:
        raise ValueError("expected an odd N >= 3")
    value=pow(2,(n+1)//2-guess,n)
    for sign,r in ((1,value),(-1,pow(value,-1,n))):
        if r & (r-1):
            continue
        offset=sign*(r.bit_length()-1)
        h=guess+offset
        if h<1 or h*h<n:
            continue
        d=isqrt(h*h-n)
        if d*d==h*h-n and 1<h-d<h+d and (h-d)*(h+d)==n:
            return Reading(offset,h,h-d,h+d)
    return None
