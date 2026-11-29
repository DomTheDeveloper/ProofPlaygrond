"""Bound L(1, chi) unconditionally using small primes, an exact fixed-point Euler product, and a tail bound."""
import argparse
import ctypes
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from pathlib import Path

F=1<<48


class Stats(ctypes.Structure):
    _fields_=[('smooth_sum',ctypes.c_int64),('coefficient_l1',ctypes.c_int64),
              ('log_norm_bound',ctypes.c_int64),('prime_count',ctypes.c_uint64),
              ('term_count',ctypes.c_uint64)]


@lru_cache(maxsize=12)
def log_grid(blog,bins):
    """ceil(2^(j/bins)) for j=0..blog*bins. All endpoints use integer square roots."""
    roots=[]
    for r in range(bins):
        v=1<<(blog*bins+r)
        for _ in range(bins.bit_length()-1):
            v=isqrt(v)
        roots.append(v)
    out=[]
    for j in range(blog*bins+1):
        k,r=divmod(j,bins)
        out.append(1<<k if r==0 else 1+(roots[r]>>(blog-k)))
    return (ctypes.c_uint64*len(out))(*out)


@lru_cache(maxsize=12)
def grid_weights(xlog,bins):
    roots=[]
    for r in range(bins):
        v=1<<(48*bins+r)
        for _ in range(bins.bit_length()-1):
            v=isqrt(v)
        roots.append(v)
    out=[]
    for j in range(xlog*bins+1):
        exponent,r=divmod(j,bins)
        t=roots[r]>>(xlog-exponent)
        out.append((F-t)**2//F)
    return (ctypes.c_int64*len(out))(*out)


@lru_cache(maxsize=1)
def backend():
    lib=ctypes.CDLL(str(Path(__file__).with_name('harmonics.so')))
    routine=lib.smooth_harmonics
    routine.argtypes=[ctypes.c_char_p,ctypes.c_uint,ctypes.c_uint,ctypes.c_uint,
                      ctypes.POINTER(ctypes.c_uint64),ctypes.POINTER(ctypes.c_int64),ctypes.POINTER(ctypes.c_int64),ctypes.POINTER(Stats)]
    routine.restype=ctypes.c_int
    return routine


@dataclass(frozen=True)
class LInterval:
    lo: Fraction
    hi: Fraction
    smooth: Fraction
    grid_error: Fraction
    arithmetic_error: Fraction
    unknown_primes: Fraction
    dirichlet_tail: Fraction
    xlog: int
    blog: int
    primes: int


def enclose_L(n, blog=25, xlog=None, bins=256):
    if n<3 or n%4!=3:
        raise ValueError('expected a promised squarefree positive N = 3 mod 4')
    D=4*n
    xlog=(D.bit_length()+1)//2+4 if xlog is None else xlog
    if not (9<=blog<=30 and blog<xlog<=min(2*blog,59) and xlog-blog<=29 and
            32<=bins<=1024 and bins&(bins-1)==0):
        raise ValueError('require 9 <= log2(B) <= 30, B < X <= B^2, log2(X) <= 59, log2(X/B) <= 29, and 32..1024 power-of-two bins')
    K=xlog*bins
    levels=xlog-blog
    peaks=(ctypes.c_int64*levels)()
    stats=Stats()
    status=backend()(str(D).encode(),xlog,blog,bins,log_grid(blog,bins),grid_weights(xlog,bins),peaks,ctypes.byref(stats))
    if status:
        raise ArithmeticError(f'fixed-point Euler product backend returned {status}')
    smooth=Fraction(stats.smooth_sum,F)
    # z A' - (zG'/G)A is known through degree K. Divide by G, integrate,
    # then multiply by G. Both formal-series l1 norms are at most M below.
    lognorm=Fraction(stats.log_norm_bound,F)
    norm_bound=1<<(-(-(3*lognorm/2)//1))
    residual=(Fraction(K*(K+1),2)+stats.term_count*Fraction(stats.coefficient_l1,F))/F
    rounding=norm_bound**2*residual + (1+3*Fraction(stats.coefficient_l1,F))/F
    # Floor log bins include all smooth n<=X and at worst a thin extra interval.
    # Each positive odd number represented has <= K/floor(bins log2(3)) factors.
    k3=(3**bins).bit_length()-1
    count=K//k3
    X=1<<xlog
    log_ratio=Fraction(count*693148,bins*1_000_000)
    log_X=Fraction(xlog*693148,1_000_000)
    # Layer-cake over sharp cutoffs uX. For uX<1 use 1+log_ratio.
    grid=log_ratio/2+(2+2*log_ratio+2*log_X)/X
    # Rosser-Schoenfeld, Theorem 5. Take one signed difference across the entire
    # sum, so internal endpoint errors multiply changes in the weights.
    weights=[Fraction(peaks[xlog-i-1]+(1<<(xlog-i))+2,F)+Fraction(2,256) for i in range(blog,xlog)]
    rough=Fraction(0)
    for i,m in enumerate(weights,blog):
        rough+=m*(Fraction(1,i)-Fraction(1,2*i*i)+Fraction(1,3*i**3))
    rough+=weights[0]*Fraction(9,8*blog**2)+weights[-1]*Fraction(9,8*xlog**2)
    for i in range(blog+1,xlog):
        rough+=abs(weights[i-blog-1]-weights[i-blog])*Fraction(9,8*i*i)
    # The tangent-line remainder is convex, and its even finite Fourier
    # pairing is bounded by the positive Fejer kernel (proof in JUMPS.md).
    tail=Fraction(isqrt(D)+1,2*X)
    radius=rounding+grid+rough+tail
    return LInterval(smooth-radius,smooth+radius,smooth,grid,rounding,rough,tail,
                     xlog,blog,stats.prime_count)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int)
    p.add_argument('--blog',type=int,default=25)
    p.add_argument('--xlog',type=int)
    p.add_argument('--bins',type=int,default=256)
    a=p.parse_args()
    x=enclose_L(a.n,a.blog,a.xlog,a.bins)
    for name,value in vars(x).items():
        print(name,value if isinstance(value,int) else float(value))
