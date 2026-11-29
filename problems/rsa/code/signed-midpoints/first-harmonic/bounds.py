"""Rigorous, outward-rounded fixed-point intervals for the first real harmonic."""
from functools import lru_cache
from math import isqrt
from fractions import Fraction

SCALE = 1 << 96
EPS = SCALE // 256


def ceildiv(a, b):
    return -((-a) // b)


def mul_pos(x, y):
    return (x[0]*y[0]//SCALE, ceildiv(x[1]*y[1], SCALE))


def atan_inverse(n):
    lo = hi = 0
    power = n
    for k in range(35):
        denom = (2*k + 1)*power
        a, b = SCALE//denom, ceildiv(SCALE,denom)
        if k % 2:
            lo -= b; hi -= a
        else:
            lo += a; hi += b
        power *= n*n
    # The first omitted term is negative.
    return lo-ceildiv(SCALE,71*power), hi


a5, a239 = atan_inverse(5), atan_inverse(239)
PI = 16*a5[0]-4*a239[1], 16*a5[1]-4*a239[0]


def log_ratio(n, d):
    """Enclose log(n/d), for 1 <= n/d <= 2, by the atanh expansion."""
    if not 0 < d <= n <= 2*d:
        raise ValueError('ratio outside [1,2]')
    x, y = n-d, n+d
    u = x*SCALE//y, ceildiv(x*SCALE,y)
    u2 = mul_pos(u,u)
    term = u
    lo = hi = 0
    for j in range(32):
        lo += term[0]//(2*j+1); hi += ceildiv(term[1],2*j+1)
        term = mul_pos(term,u2)
    # The positive tail is <= 2*u^65/(65*(1-u^2)), and u<=1/3.
    return 2*lo, 2*hi+ceildiv(9*term[1],260)


LOG2 = log_ratio(2,1)


@lru_cache(maxsize=64)
def log_integer(n):
    b=n.bit_length()-1
    low,high=log_ratio(n,1<<b)
    return b*LOG2[0]+low,b*LOG2[1]+high


def cosine(theta):
    """Taylor series with signed interval arithmetic through the positive x^40/40! term."""
    squared=mul_pos(theta,theta)
    low=high=SCALE
    term=(SCALE,SCALE)
    for j in range(1,21):
        a,b=mul_pos(term,squared);factor=(2*j-1)*(2*j)
        term=(a//factor,ceildiv(b,factor))
        if j%2:
            low-=term[1];high-=term[0]
        else:
            low+=term[0];high+=term[1]
    omitted=ceildiv(mul_pos(term,squared)[1],41*42)
    return max(-SCALE,low-omitted),min(SCALE,high)


def score(n,t):
    k=(n.bit_length()+1)//2;m=k-1
    # For used full-width products and admissible rows, t^2/n lies in [1,2].
    z=log_ratio(t*t,n); a,b=log_integer(n)
    angle=(2*m*PI[0]*z[0]//b,ceildiv(2*m*PI[1]*z[1],a))
    cl,ch=cosine(angle)
    return max(0,2*(SCALE-ch)),min(4*SCALE,2*(SCALE-cl))


def feasible(n):
    k=(n.bit_length()+1)//2
    return isqrt(n-1)+1,min((1<<k)-1,n//(1<<(k-1)))


def interval_reading(n,lo,hi):
    low=score(n,lo)[0];high=score(n,hi)[1]
    if low>high:
        raise ArithmeticError('unordered interval')
    return low,high


def certificate(n,lo=None,hi=None):
    a,b=feasible(n)
    if lo is None:lo,hi=a,b
    if not (a<=lo<=hi<=b):raise ValueError('invalid promised factor interval')
    low,high=interval_reading(n,lo,hi)
    # The dyadic rational (low+high)/(2*SCALE) incurs no rounding at any size.
    return {'row_low':str(lo),'row_high':str(hi),'low_ticks':str(low),'high_ticks':str(high),
            'within_tolerance':high-low<=2*EPS}


def certified_midpoint(record):
    return Fraction(int(record['low_ticks'])+int(record['high_ticks']),2*SCALE)
