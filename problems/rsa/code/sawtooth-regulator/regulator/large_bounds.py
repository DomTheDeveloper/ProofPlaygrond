"""Unconditional bounds from a finite continued fraction prefix and the analytic kernel."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt
from pathlib import Path

from fast_eval import plan


def prefix_bounds(n, steps):
    if n < 3 or n % 4 != 3 or steps <= 0:
        raise ValueError('expected squarefree N = 3 mod 4 and a positive step count')
    root = isqrt(n)
    p, q, digit = 0, 1, root
    x, previous, shift = 1, 0, 0
    symmetry_seen = False
    for count in range(1, steps+1):
        x, previous = digit*x+previous, x
        drop = max(0,x.bit_length()-96)
        if drop:
            x, previous = x >> drop, previous >> drop
            shift += drop
        p = digit*q - p
        q = (n-p*p)//q
        digit = (root+p)//q
        symmetry_seen |= 2*p == digit*q
        if q == 1:
            break
    # The fundamental numerator is at least 2^power, so R > power ln(2).
    power = x.bit_length()-1+shift
    # A prefix before the middle has a disjoint reversed suffix. The full
    # numerator is >= x^2/(root+1) by the positive continuant product rule.
    fundamental_power = power if symmetry_seen else max(power, 2*power-root.bit_length())
    r_floor = fundamental_power*693147//1000000
    M, _, _ = plan(4*n, 0)
    # For odd n <= M the erfc part of w contributes <= sqrt(N)(1 + ln(M)/2).
    # Over all positive integers the E1 part contributes <= sqrt(N).
    # The original absolute tail beyond M is <= 1/8.
    l_majorant = 2 + Fraction(M.bit_length()*693148,2_000_000)
    t_ceil = -(-( (root+1)*l_majorant + Fraction(1,8)) // 1)
    return dict(steps=count, period_closed=(q==1), symmetry_seen=symmetry_seen,
                period_strict_lower=(count-1 if q == 1 else count if symmetry_seen else 2*count),
                prefix_numerator_exponent=power, fundamental_numerator_exponent=fundamental_power,
                R_strict_lower=r_floor, T_strict_lower=r_floor, T_upper=t_ceil,
                analytic_cutoff=M)


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('number')
    parser.add_argument('--steps',type=int,default=1_000_000)
    args=parser.parse_args()
    n=int(args.number) if args.number.isdecimal() else int(Path(args.number).read_text().strip())
    for k,v in prefix_bounds(n,args.steps).items():
        print(k,v)
