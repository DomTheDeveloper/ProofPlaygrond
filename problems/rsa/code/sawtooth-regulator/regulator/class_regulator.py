"""Certified ordinary h, regulator R, and hR for a promised squarefree N = 3 mod 4."""
import argparse
import ctypes
from dataclasses import dataclass
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

from fast_eval import enclose, get_moment_function, plan
from kernel import Kernel


@dataclass(frozen=True)
class Regulator:
    lo: Fraction
    hi: Fraction
    period: int
    central_norm: int


def pell_numerator(n, bits, max_steps):
    """Enclose the fundamental numerator as 2^shift [lo, hi] and return its period and central norm."""
    root = isqrt(n)
    library = Path(__file__).with_name('regulator.so')
    if n.bit_length() <= 64 and library.is_file() and max_steps.bit_length() <= 64:
        fn = ctypes.CDLL(str(library)).pell_numerator
        word = ctypes.c_ulong
        fn.argtypes = [word] * 4 + [ctypes.POINTER(word)] * 3 + [ctypes.c_char_p, ctypes.c_size_t]
        fn.restype = ctypes.c_int
        period, exponent, central = word(), word(), word()
        buf = ctypes.create_string_buffer(bits // 2 + 64)
        status = fn(n, root, max_steps, bits, ctypes.byref(period), ctypes.byref(exponent), ctypes.byref(central),
                    buf, len(buf))
        if status == 1:
            raise ValueError(f'continued fraction exceeded the {max_steps:,}-step budget')
        if status:
            raise ArithmeticError('native convergent interval calculation failed')
        low, high = (int(v, 16) for v in buf.value.split())
        return low, high, exponent.value, period.value, central.value

    # Portable path also handles radicands above 64 bits.
    p, q, digit, exponent = 0, 1, root, 0
    low, low_prev = 1, 0
    high, high_prev = 1, 0
    midpoint = central = 0
    for period in range(1, max_steps + 1):
        low, low_prev = digit*low+low_prev, low
        high, high_prev = digit*high+high_prev, high
        drop = high.bit_length() - bits
        if drop > 0:
            low, low_prev = low >> drop, low_prev >> drop
            high, high_prev = -(-high >> drop), -(-high_prev >> drop)
            exponent += drop
        p = digit*q - p
        q = (n - p*p)//q
        digit = (root+p)//q
        if q == 1:
            if not midpoint or period != 2*midpoint:
                raise ArithmeticError('invalid continued fraction symmetry')
            return low, high, exponent, period, central
        if not midpoint and 2*p == digit*q:
            midpoint, central = period, q
    raise ValueError(f'continued fraction exceeded the {max_steps:,}-step budget')


def fundamental_regulator(n, digits=40, max_steps=50_000_000):
    if n < 3 or n % 4 != 3 or digits < 1 or max_steps < 1:
        raise ValueError('expected a squarefree positive N = 3 mod 4 and positive precision and budget')
    # Include enough guards for rounding once per step and the magnitude of R.
    bits = ((digits+5)*3322+999)//1000 + 2*max_steps.bit_length() + n.bit_length() + 24
    low, high, exponent, period, central = pell_numerator(n, bits, max_steps)
    if low < 2:
        raise ArithmeticError('insufficient convergent precision')
    prec = digits + 25 + len(str(n)) + len(str(max_steps))
    down = Context(prec=prec, rounding=ROUND_FLOOR)
    up = Context(prec=prec, rounding=ROUND_CEILING)
    # Decimal.ln and sqrt round to nearest even. An adjacent rounded number encloses them.
    if exponent:
        log2 = down.ln(Decimal(2))
        loglo = down.next_minus(down.ln(Decimal(2*low-1)))
        loghi = up.next_plus(up.ln(Decimal(2*high)))
        lower = down.add(loglo, down.multiply(exponent, down.next_minus(log2)))
        upper = up.add(loghi, up.multiply(exponent, up.next_plus(log2)))
    else:
        rootlo = down.next_minus(down.sqrt(Decimal(low*low-1)))
        roothi = up.next_plus(up.sqrt(Decimal(high*high-1)))
        lower = down.next_minus(down.ln(down.add(low, rootlo)))
        upper = up.next_plus(up.ln(up.add(high, roothi)))
    lo, hi = Fraction(lower), Fraction(upper)
    if lo <= 0 or hi < lo or hi-lo >= Fraction(1, 10**digits):
        raise ArithmeticError('regulator width check failed')
    return Regulator(lo, hi, period, central)


@dataclass(frozen=True)
class ClassNumber:
    h: int
    endpoint: int
    cutoff: int
    blocks: int
    kernel_calls: int
    analytic_lo: Fraction
    analytic_hi: Fraction


def weighted_bounds(coefficient, interval):
    low, high = interval
    if coefficient < 0:
        return coefficient*high, coefficient*low
    return coefficient*low, coefficient*high


def isolate_class_number(n, regulator, max_indices=250_000_000, density=40):
    """Stop once the coarse interval for hR divided by R contains one positive integer."""
    if max_indices < 0 or density < 2:
        raise ValueError('expected nonnegative index budget and block density at least 2')
    D = 4*n
    cutoff, _, _ = plan(D, 0)
    scale = D.bit_length() + 48
    denominator = 2 << scale
    moments, _ = get_moment_function(D, False, min((max_indices+2)//2, 1 << 27))
    blocks = []
    # Odd n only; w is positive and decreasing. Successive blocks share a boundary.
    with Kernel(D, 2*scale+32, scale) as kernel:
        a = 1
        left = kernel.bounds(a)
        while a <= cutoff:
            count = min(max(1, a//(2*density)), (cutoff-a)//2+1)
            b = a + 2*count
            right = kernel.bounds(b)
            blocks.append((a, b, count, left, right))
            a, left = b, right
    kernel_calls = len(blocks)+1
    # All integers in the interval bookkeeping are in units of 1/(2*2^scale).
    tail = (denominator//8) + sum(2*c*left[1] for _,_,c,left,_ in blocks)
    sqrt_D_ceiling = isqrt(D)+1
    lo = hi = 0
    for idx, (a, b, count, left, right) in enumerate(blocks, 1):
        if b-2 > max_indices:
            raise ValueError(f'class number still ambiguous at index budget {max_indices:,}')
        values = moments(a, b, int(count > 1))
        signed_count = values[0]
        w_min = left[0] if count == 1 else right[0]
        middle = signed_count*(w_min+left[1])
        uncertainty = count*(left[1]-w_min)
        block_lo, block_hi = middle-uncertainty, middle+uncertainty
        if count > 1:
            # Linear interpolation with |w''(x)| <= 8 sqrt(D)/x^3.
            width = b-a
            first = width*signed_count-values[1]
            second = values[1]
            lo_a, hi_a = weighted_bounds(first, left)
            lo_b, hi_b = weighted_bounds(second, right)
            line_lo, line_hi = lo_a+lo_b, hi_a+hi_b
            error = -(-(denominator*count*sqrt_D_ceiling*width**2) // a**3)
            block_lo = max(block_lo, 2*line_lo//width-error)
            block_hi = min(block_hi, -((-2*line_hi)//width)+error)
        if block_lo > block_hi:
            raise ArithmeticError('inconsistent block enclosures')
        lo += block_lo
        hi += block_hi
        tail -= 2*count*left[1]
        t_low = Fraction(lo-tail, denominator)
        t_high = Fraction(hi+tail, denominator)
        first = max(1, -(-t_low // regulator.hi)) if t_low > 0 else 1
        last = t_high // regulator.lo
        if last < first:
            raise ArithmeticError('the analytic and regulator certificates are inconsistent')
        if first == last:
            return ClassNumber(first, b-2, cutoff, idx, kernel_calls, t_low, t_high)
    full_cutoff, _, _ = plan(D, 2)
    if full_cutoff <= max_indices:
        result = enclose(D, 2, max_terms=max_indices)
        t_low = Fraction(result['lo'], 1 << result['scale'])
        t_high = Fraction(result['hi'], 1 << result['scale'])
        first = max(1, -(-t_low // regulator.hi))
        if first == t_high // regulator.lo:
            return ClassNumber(first, full_cutoff, full_cutoff, len(blocks), kernel_calls+result['kernel_calls'],
                               t_low, t_high)
    raise ValueError('coarse enclosure admits multiple class numbers; increase the index budget or density')


def class_regulator(n, digits=40, max_steps=50_000_000, max_indices=250_000_000, density=40):
    reg = fundamental_regulator(n, digits, max_steps)
    h = isolate_class_number(n, reg, max_indices, density)
    # R times h can lose decimal digits of absolute accuracy; recompute only if necessary.
    if h.h*(reg.hi-reg.lo) >= Fraction(1, 10**digits):
        reg = fundamental_regulator(n, digits + len(str(h.h)), max_steps)
    return reg, h


def decimal_endpoint(x, digits, upper):
    ctx = Context(prec=digits + len(str(abs(x.numerator)//x.denominator)) + 3,
                  rounding=ROUND_CEILING if upper else ROUND_FLOOR)
    return ctx.divide(x.numerator, x.denominator)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('--digits', type=int, default=40)
    parser.add_argument('--max-steps', type=int, default=50_000_000)
    parser.add_argument('--max-indices', type=int, default=250_000_000)
    parser.add_argument('--density', type=int, default=40)
    args = parser.parse_args()
    try:
        reg, h = class_regulator(args.n, args.digits, args.max_steps, args.max_indices, args.density)
    except ValueError as exc:
        parser.exit(2, f'{exc}\n')
    print(f'period = {reg.period}; h = {h.h}; last signed index = {h.endpoint}; full cutoff = {h.cutoff}')
    split = gcd(args.n, reg.central_norm)
    print('central norm:', reg.central_norm)
    if 1 < split < args.n:
        print('midpoint factors:', split, args.n//split)
    print('coarse T enclosure:', decimal_endpoint(h.analytic_lo, 8, False), decimal_endpoint(h.analytic_hi, 8, True))
    for name, lo, hi in [('R', reg.lo, reg.hi), ('hR', h.h*reg.lo, h.h*reg.hi)]:
        print(name, 'in', decimal_endpoint(lo, args.digits, False), decimal_endpoint(hi, args.digits, True))


if __name__ == '__main__':
    main()
