"""Reproduce finite relation checks, timings and an exact dyadic check at 667."""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter
import sys
from unit_relation import regulator_multiple, verify_relation, smooth_relations, relation_candidates

CASES = [
    (667, 50, 150), (916243, 100, 500), (3281741531, 200, 3000),
    (681585434147, 500, 20000), (215291560049347, 500, 20000),
    (53554836153536339, 2000, 400000), (16523277613589278691, 4000, 700000),
    (3217906460901164462011, 3500, 1600000), (809043603580509622090979, 6500, 2000000)
]


def multiply(left, right, n):
    a,b = left
    c,d = right
    return a*c + n*b*d, a*d + b*c


def exact_unit(n, certificate):
    total = (Fraction(1), Fraction(0))
    for x,c in certificate.items():
        ratio = (Fraction(x*x+n, x*x-n), Fraction(2*x, x*x-n))
        if c < 0:
            ratio = (ratio[0], -ratio[1])
        for _ in range(abs(c)):
            total = multiply(total, ratio, n)
    return total


def small_oracle():
    n = 667
    distance, relation = regulator_multiple(n, 50, 150)
    u,v = exact_unit(n, relation)
    assert u.denominator == v.denominator == 1 and u*u - n*v*v == 1
    u,v = int(u), abs(int(v))
    with localcontext() as ctx:
        ctx.prec = 65
        exact_log = (Decimal(u) + v*Decimal(n).sqrt()).ln()
        assert distance.lower <= exact_log <= distance.upper
    print('667 rational-arithmetic unit or its inverse:', u, v)
    half_u = isqrt((u+1)//2)
    assert 2*half_u*half_u == u+1
    half_v = v//(2*half_u)
    assert 2*half_u*half_v == v and half_u*half_u - n*half_v*half_v == 1
    split = gcd(half_u - 1, n)
    assert 1 < split < n
    print('667 integer halving:', half_u, half_v, 'factors:', split, n // split)
    # The even-period midpoint is also visible directly for this small control.
    root = digit = isqrt(n)
    p, q = 0, 1
    a_prev,a = 0,1
    b_prev,b = 1,0
    for index in range(1, 100):
        a_prev,a = a,digit*a+a_prev
        b_prev,b = b,digit*b+b_prev
        p = digit*q - p
        q = (n-p*p)//q
        digit = (root+p)//q
        if digit*q == 2*p:
            break
    assert q == abs(a*a-n*b*b) and q == split
    with localcontext() as ctx:
        ctx.prec = 65
        half_distance = (Decimal(a) + b*Decimal(n).sqrt()).ln() - Decimal(q).ln()/2
        assert distance.lower/4 <= half_distance <= distance.upper/4
    print('667 CF index, convergent, norm, and verified T/4 coordinate:', index,a,b,q,half_distance)


def main():
    small_oracle()
    print('bits N B span seconds support lower upper optional_gcd')
    for n,bound,span in CASES:
        start = perf_counter()
        result = regulator_multiple(n, bound, span)
        elapsed = perf_counter() - start
        if result is None:
            print(n.bit_length(),n,bound,span,round(elapsed,3),'no nontrivial relation',flush=True)
            continue
        distance, relation = result
        split = verify_relation(n, relation, bound)
        assert split is None or n % split == 0
        print(n.bit_length(),n,bound,span,round(elapsed,3),len(relation),
              distance.lower,distance.upper,split,flush=True)
    # This second test is a congruence-of-squares extraction. The first
    # distance interval above used only the first nontrivial relation.
    n, bound, span = CASES[-1]
    start = perf_counter()
    for index, certificate in enumerate(relation_candidates(n, bound, span), 1):
        factor = verify_relation(n, certificate, bound)
        if factor:
            print('80-bit square congruence: relation, factors, seconds:',
                  index, factor, n//factor, round(perf_counter()-start, 3), flush=True)
            break
        if index == 80:
            raise AssertionError('The deterministic 80-bit control failed to split.')
    if len(sys.argv) > 1:
        n = int(Path(sys.argv[1]).read_text())
        start = perf_counter()
        smooth = sum(1 for _ in smooth_relations(n, 4000, 100000))
        print('Public large input; bits, bound, span, smooths, seconds:',
              n.bit_length(), 4000, 100000, smooth, round(perf_counter()-start,3))

if __name__ == '__main__':
    main()
