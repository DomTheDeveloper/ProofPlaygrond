"""Blocked progression products and an exact semiprime sign test.

The optional local GMP accelerator handles a single packed integer multiply.
All polynomial evaluation and arithmetic logic has a standard-library path.
"""
import ctypes
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
from factor_bands import factor_limits, log_midpoint


@lru_cache(maxsize=1)
def _native_mul():
    library = Path(__file__).with_name('packed_mul.so')
    if not library.exists():
        return None
    dll = ctypes.CDLL(str(library))
    mul = dll.packed_mul
    size, pointer = ctypes.c_size_t, ctypes.c_void_p
    mul.argtypes = [pointer, size, pointer, size, pointer, size]
    mul.restype = ctypes.c_int
    return mul


def _convolve(a, b, n, terms):
    """Truncated convolution modulo n, packed with enough bits to avoid carries."""
    if min(len(a), len(b)) < 10:
        out = [0] * terms
        for i, x in enumerate(a):
            for j in range(min(len(b), terms - i)):
                out[i+j] += x*b[j]
        return [x % n for x in out]
    width = (2*n.bit_length() + min(len(a),len(b)).bit_length() + 7)//8
    lhs = b''.join(x.to_bytes(width,'little') for x in a)
    rhs = b''.join(x.to_bytes(width,'little') for x in b)
    size = width * (len(a)+len(b)-1)
    mul = _native_mul()
    if mul is None:
        product = int.from_bytes(lhs,'little') * int.from_bytes(rhs,'little')
        raw = product.to_bytes(size,'little')
    else:
        output = ctypes.create_string_buffer(size)
        if not mul(lhs,len(lhs),rhs,len(rhs),output,size):
            raise ArithmeticError("coefficient packing overflow")
        raw = output.raw
    return [int.from_bytes(raw[i:i+width],'little') % n
            for i in range(0,terms*width,width)]


def direct_product(n, start, step, count):
    if n < 2 or count < 0:
        raise ValueError("expected modulus >= 2 and count >= 0")
    if step == 0:
        return pow(start, count, n)
    out = 1
    for x in range(start, start+step*count, step):
        out = out*x % n
    return out


def _factorials(n, block):
    fac = [1] * (block+1)
    for j in range(1, block+1):
        fac[j] = (fac[j-1]*j) % n
    if gcd(fac[-1], n) != 1:
        return None
    invfac = [1] * (block+1)
    invfac[-1] = pow(fac[-1], -1, n)
    for j in range(block, 0, -1):
        invfac[j-1] = invfac[j]*j % n
    return fac, invfac


def _double_blocks(values, shift, n, fac, invfac):
    """If values[i]=P_t(i), evaluate P_t(i) P_t(i+t/block) for i=0..2t."""
    t = len(values) - 1
    end = 2*t+1
    # Forward differences are the coefficients in the binomial basis.
    weighted = [v*invfac[i] % n for i,v in enumerate(values)]
    signs = [invfac[i] if i%2 == 0 else (-invfac[i]) % n for i in range(t+1)]
    differences = [v*fac[i] % n for i,v in enumerate(_convolve(weighted, signs, n, t+1))]
    # Vandermonde's identity shifts that polynomial by 'shift'.
    binom = [1]
    for i in range(1, t+1):
        inv_i = fac[i-1] * invfac[i] % n
        binom.append(binom[-1] * (shift-i+1) % n * inv_i % n)
    shifted = _convolve(differences[::-1], binom, n, t+1)[::-1]
    def integer_values(coeffs):
        scaled = [v*invfac[i] % n for i,v in enumerate(coeffs)]
        conv = _convolve(scaled, invfac[:end], n, end)
        return [v*fac[i] % n for i,v in enumerate(conv)]
    first, second = integer_values(differences), integer_values(shifted)
    return [a*b % n for a,b in zip(first,second)]


def blocked_product(n, start, step, count):
    """Exact product of start + j*step modulo n, 0 <= j < count.

    A power-of-two block side s with s^2 >= count is used. For moduli having
    a factor <= s, interpolation denominators can be nonunits. The ordinary
    progression product then supplies the same exact answer.
    """
    if n < 2 or count < 0:
        raise ValueError("expected modulus >= 2 and count >= 0")
    if count < 64 or step == 0:
        return direct_product(n, start, step, count)
    block = 1 << ((isqrt(count-1)).bit_length())
    tables = _factorials(n, block)
    if tables is None:
        return direct_product(n, start, step, count)
    fac, invfac = tables
    inv_block = pow(block,-1,n)
    values = [start % n, (start + step*block) % n]
    t = 1
    while t < block:
        values = _double_blocks(values, t*inv_block % n, n, fac, invfac)
        t *= 2
    full, tail = divmod(count, block)
    out = 1
    for value in values[:full]:
        out = out*value % n
    last = direct_product(n, start + step*block*full, step, tail)
    return out*last % n


def odd_interval(n, lo, hi):
    start = lo | 1
    return start, max(0, (hi-start)//2+1)


def range_sign(n, bits):
    """Exact direction for an odd semiprime with equal bit lengths. Returns
    (above original geometric midpoint?, verified factor if in shorter half,
    number of odd positions covered). Memory is proportional to sqrt(count).
    """
    lo,hi = factor_limits(n,bits)
    mid = log_midpoint(n,bits)
    ranges = (odd_interval(n,lo,min(mid,hi)), odd_interval(n,max(lo,mid+1),hi))
    side = int(ranges[1][1] < ranges[0][1])
    start, count = ranges[side]
    g = gcd(blocked_product(n, start, 2, count), n)
    if g == 1:
        return not bool(side), None, count
    if not (lo <= g <= hi and g < n and n%g == 0):
        raise ValueError("input does not meet the semiprime band assumptions")
    return g > mid, g, count


def range_factor(n, bits):
    """Recover the smaller factor by covering the entire feasible odd interval."""
    lo, hi = factor_limits(n, bits)
    start, count = odd_interval(n, lo, hi)
    g = gcd(blocked_product(n, start, 2, count), n)
    if not (1 < g < n and lo <= g <= hi and n % g == 0):
        raise ValueError("input does not meet the semiprime band assumptions")
    return g, n//g
