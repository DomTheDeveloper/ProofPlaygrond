"""Independent class-number/regulator oracle for modest squarefree n = 2 or 3 mod 4.

Uses quadratic ideals and integer continued fractions. The final logarithm is
enclosed using the documented correctly-rounded Decimal square root and log.
For very small n, --sine also evaluates the independent finite character sum.
"""
import argparse
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
from math import isqrt

from sympy import divisors, factorint, kronecker_symbol


def reduced_class_number(n):
    root = isqrt(n)
    # Reduced irrationals alpha=(sqrt(n)+p)/q have alpha>1 and -1<alpha'<0.
    # For each q|n-p^2 the interval forces one choice of p in its residue class.
    states = set()
    for shift in range(1, root + 1):
        for denominator in divisors(n - shift * shift):
            if root - shift < denominator <= root + shift:
                states.add((shift, denominator))
    count = 0
    while states:
        count += 1
        start = next(iter(states))
        shift, denominator = start
        while True:
            states.remove((shift, denominator))
            digit = (root + shift) // denominator
            shift = digit * denominator - shift
            denominator = (n - shift * shift) // denominator
            if (shift, denominator) == start:
                break
    return count


def fundamental_unit(n):
    root = isqrt(n)
    shift, denominator, digit = 0, 1, root
    older_x, x, older_y, y = 0, 1, 1, 0
    while True:
        older_x, x = x, digit * x + older_x
        older_y, y = y, digit * y + older_y
        shift = digit * denominator - shift
        denominator = (n - shift * shift) // denominator
        if denominator == 1:
            assert abs(x*x - n*y*y) == 1
            return x, y
        digit = (root + shift) // denominator


def regulator_product(n, digits=50):
    if n < 2 or n % 4 not in (2, 3) or any(e > 1 for e in factorint(n).values()):
        raise ValueError('expected a positive squarefree radicand congruent to 2 or 3 modulo 4')
    h = reduced_class_number(n)
    x, y = fundamental_unit(n)
    with localcontext() as ctx:
        ctx.prec = digits
        root = Decimal(n).sqrt()
        ctx.rounding = ROUND_FLOOR
        eps_lower = Decimal(x) + Decimal(y) * root.next_minus()
        lower = h * eps_lower.ln().next_minus()
        ctx.rounding = ROUND_CEILING
        eps_upper = Decimal(x) + Decimal(y) * root.next_plus()
        upper = h * eps_upper.ln().next_plus()
    return h, lower, upper


def sine_interval(n, digits=40):
    from mpmath import iv
    iv.dps = digits
    delta = 4 * n
    total = iv.mpf(0)
    # Even character; pair the identical contributions at a and delta-a.
    for a in range(1, delta // 2, 2):
        char = int(kronecker_symbol(delta, a))
        if char:
            total -= char * iv.log(2 * iv.sin(iv.pi * a / delta))
    return total


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('radicands', type=int, nargs='+')
    parser.add_argument('--sine', action='store_true')
    args = parser.parse_args()
    for n in args.radicands:
        h, low, high = regulator_product(n)
        print(f'{n}  h={h}  hR=[{low}, {high}]', flush=True)
        if args.sine:
            print('finite sine enclosure:', sine_interval(n), flush=True)
