"""Outward-rounded real intervals, measured in integer ticks of a common scale."""
from math import isqrt
from functools import lru_cache
from characters import inert_primes


def ceildiv(a,b):
    return -((-a)//b)


def root_up(n):
    root = isqrt(n)
    return root + (root*root != n)


class Fixed:
    def __init__(self, bits):
        self.bits = bits
        self.one = 1 << bits

    def constant(self, x):
        return x*self.one, x*self.one

    @staticmethod
    def add(a,b):
        return a[0]+b[0], a[1]+b[1]

    @staticmethod
    def subtract(a,b):
        return a[0]-b[1], a[1]-b[0]

    def multiply(self,a,b):
        products=(a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
        return min(products)//self.one, ceildiv(max(products),self.one)

    def square(self,a):
        low=0 if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2)
        return low//self.one,ceildiv(max(a[0]**2,a[1]**2),self.one)

    def divide_positive(self,a,b):
        if a[0]<0 or b[0]<=0:
            raise ValueError("expected nonnegative numerator and positive denominator")
        return a[0]*self.one//b[1],ceildiv(a[1]*self.one,b[0])

    def root(self,integer,levels):
        lo=hi=integer*self.one
        for _ in range(levels):
            lo=isqrt(lo*self.one)
            hi=root_up(hi*self.one)
        return lo,hi

    def unit_power(self,integer,levels):
        return self.divide_positive(self.constant(1), self.root(integer,levels))

    def nearest(self,interval):
        s=self.one
        lo=(2*interval[0]+s)//(2*s)
        hi=(2*interval[1]+s)//(2*s)
        if lo!=hi:
            raise ArithmeticError("the interval crosses an integer rounding boundary")
        return lo


def beta(fixed, levels):
    """Dirichlet beta at s=1/2^levels using Euler's alternating-series transform.

    The j-th signed binomial difference of (2m+1)^-s lies in [0,1]
    by its positive Laplace integral. This bounds the analytic tail.
    """
    length=fixed.bits+6
    values=[fixed.unit_power(2*i+1,levels) for i in range(length)]
    u=max(hi-lo for lo,hi in values)
    a=[lo for lo,hi in values]
    total=0
    for j in range(length):
        total+=a[0]//(1<<(j+1))
        a=[x-y for x,y in zip(a,a[1:])]
    evaluation_error=ceildiv(length*u,2)
    return total-evaluation_error,total+length+evaluation_error+ceildiv(fixed.one,1<<length)


@lru_cache(maxsize=20)
def public_multiplier(k,root_index=1024):
    """k bounds the factor bit length. 1/root_index is the real argument."""
    if root_index<2 or root_index & (root_index-1) or k<1:
        raise ValueError("the root index must be a positive power of two above one")
    levels=root_index.bit_length()-1
    f=Fixed(k+ceildiv(k,root_index)-1+2*levels+112)
    beta_value=beta(f,levels)
    threshold=4*root_index*root_index*(1<<(k+ceildiv(k,root_index)))
    gain=f.constant(1)
    chosen=[]
    for ell in inert_primes(-4, 2*(k+2*levels)+48):
        gain=f.multiply(gain,f.add(f.constant(1),f.unit_power(ell,levels)))
        chosen.append(ell)
        if gain[0] >= threshold*f.one:
            return f,levels,tuple(chosen),beta_value,gain,f.multiply(beta_value,gain)
    raise ArithmeticError("insufficient padding pool")


def signed_one(f, eps, term):
    if eps==1:
        return f.subtract(f.constant(1),term)
    return f.add(f.constant(1),term)


def decode_integer_value(n,reading,k=1024,root_index=1024):
    """Decode an integer within 1/2 of the padded L-value, and verify the pair."""
    f,levels,_,_,_,amplitude=public_multiplier(k,root_index)
    eta=1 if n%4==1 else -1
    half=f.one//2
    q=f.divide_positive((reading*f.one-half,reading*f.one+half),amplitude)
    u=f.root(n,levels)
    z=f.add(f.multiply(u,f.subtract(f.constant(1),q)),f.constant(eta))
    w=u if eta==1 else (-u[1],-u[0])
    for step in range(levels):
        z=f.subtract(f.square(z),(2*w[0],2*w[1]))
        if step+1<levels:
            w=f.square(w)
    # S=p+q is an integer. A unique integer in the enclosure is a certificate.
    lo=ceildiv(z[0],f.one);hi=z[1]//f.one
    if lo!=hi:
        raise ArithmeticError("the interval does not isolate exactly one sum")
    disc=lo*lo-4*n
    if disc<0:
        raise ArithmeticError("negative discriminant")
    d=isqrt(disc)
    p=(lo+d)//2;q=(lo-d)//2
    if not (d*d==disc and p*q==n and 1<q<p):
        raise ArithmeticError("integer product check failed")
    return p,q,(z[1]-z[0])/f.one
