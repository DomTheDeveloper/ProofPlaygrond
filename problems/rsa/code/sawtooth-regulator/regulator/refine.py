"""Refine a coarse analytic interval with a verified real-quadratic unit."""
from argparse import ArgumentParser
from fractions import Fraction

from fast_eval import enclose
from unit_relation import interval_for_relation, regulator_multiple


def refine(n, analytic, unit_distance, max_denominator=4096):
    """Return an exact rational enclosure and a certified ratio h/m, or None.

    Both input intervals must already be certified. The analytic interval encloses
    hR; the unit interval encloses mR. This test is for squarefree n = 3 mod 4.
    """
    if n < 3 or n % 4 != 3 or max_denominator < 1:
        raise ValueError('expected squarefree n = 3 mod 4 and a positive denominator bound')
    lo_t = Fraction(analytic['lo'], 1 << analytic['scale'])
    hi_t = Fraction(analytic['hi'], 1 << analytic['scale'])
    lo_u, hi_u = Fraction(unit_distance.lower), Fraction(unit_distance.upper)
    if min(lo_u,lo_t) <= 0:
        return None
    ratio = ((lo_t+hi_t)/(lo_u+hi_u)).limit_denominator(max_denominator)
    a, b = ratio.denominator, ratio.numerator
    if b <= 0:
        return None
    # Every nontrivial positive unit is at least sqrt(n); ln(2)/2 > 1/3.
    # The smallest possible positive norm-one unit is at least 2+sqrt(3).
    minimum_regulator = max(1, (n.bit_length()-1)//3)
    error = max(abs(a*lo_t-b*hi_u),abs(a*hi_t-b*lo_u))
    if error >= minimum_regulator:
        return None
    # a*h - b*m is integral. The proven gap therefore forces it to vanish.
    lo, hi = max(lo_t,ratio*lo_u), min(hi_t,ratio*hi_u)
    if lo > hi:
        raise ArithmeticError('certified intervals are inconsistent')
    return ratio, lo, hi


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('n',type=int)
    ap.add_argument('--bound',type=int,default=500)
    ap.add_argument('--span',type=int,default=20000)
    ap.add_argument('--max-terms',type=int,default=100000000)
    ap.add_argument('--max-denominator',type=int,default=4096)
    ap.add_argument('--extra-digits',type=int,default=0,help='additional digits for a verified unit logarithm')
    args=ap.parse_args()
    analytic = enclose(4*args.n, max_terms=args.max_terms)
    relation = regulator_multiple(args.n,args.bound,args.span)
    result = None
    if relation:
        distance, coefficients = relation
        if args.extra_digits:
            distance = interval_for_relation(args.n,coefficients,args.extra_digits)
        result = refine(args.n,analytic,distance,args.max_denominator)
    if result is None:
        print('The two selected enclosures did not certify a positive rational ratio.')
        return
    ratio, lo, hi = result
    print('Proved hR / (mR) =',ratio)
    print('Lower bound (exact):',lo)
    print('Upper bound (exact):',hi)
    print('Absolute interval width:',f'{float(hi-lo):.3g}')

if __name__=='__main__':
    main()
