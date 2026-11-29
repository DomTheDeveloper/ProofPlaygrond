"""Repeat the checked benchmarks. The largest two inputs run only the blocked evaluator."""
import argparse
import csv
import sys
from decimal import Decimal, localcontext
from itertools import combinations

from sympy import primerange, kronecker_symbol

from fast_eval import enclose, kronecker, decimal_bound
from reference import regulator_product


def interval(result):
    return (decimal_bound(result['lo'],result['scale'],False),
            decimal_bound(result['hi'],result['scale'],True))


def verify():
    pairs = [p*q for p,q in combinations(primerange(3,101),2) if p*q % 4 == 3]
    extra = [2, 6, 10, 15, 39, 51, 667, 9799, 34579, 52907, 86747, 15347, 70747,
             391147, 1093891, 4519651, 16080091]
    inputs = sorted(set(pairs+extra))
    for n in inputs:
        _, ref_lo, ref_hi = regulator_product(n)
        approx_lo, approx_hi = interval(enclose(4*n,6))
        assert approx_lo <= ref_lo <= ref_hi <= approx_hi, n
    for D in (5,8,13,17,21,24,28,29,33,40,120,2668):
        assert all(kronecker(D,i) == int(kronecker_symbol(D,i)) for i in range(1,130))
    with localcontext() as ctx:
        ctx.prec = 60
        # The rings for 5 and 13 have ordinary class number one.
        for D in (5,13):
            x = 1 if D==5 else 3
            known = ((x+Decimal(D).sqrt())/2).ln()
            lo,hi = interval(enclose(D,25))
            assert lo < known < hi
    for D in (2668, 399991, 64320364):
        if D % 4 == 3:
            D *= 4
        gmp = enclose(D,2)
        python = enclose(D,2,force_python=True)
        assert (gmp['lo'],gmp['hi']) == (python['lo'],python['hi'])
    print(f'{len(pairs)} semiprimes in the census; {len(inputs)} distinct algebraic oracle checks passed.')
    print('Odd discriminant, character and character-backend agreement checks passed.')


def timings():
    writer = csv.writer(sys.stdout)
    writer.writerow(['N','bits_N','accuracy','mode','endpoint','kernel_calls','seconds','midpoint','radius'])
    cases = [(667,12,True),(16080091,3,True),(215291560049347,0,False)]
    for n,acc,run_direct in cases:
        results = []
        for direct in ([False,True] if run_direct else [False]):
            r = enclose(4*n,acc,direct=direct,max_terms=200_000_000)
            lo,hi = interval(r)
            results.append((lo,hi))
            writer.writerow([n,n.bit_length(),acc,'direct' if direct else 'blocked',r['M'],
                             r['kernel_calls'],round(r['seconds'],4),(lo+hi)/2,(hi-lo)/2])
            sys.stdout.flush()
        if len(results)==2:
            assert max(x[0] for x in results) <= min(x[1] for x in results)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--verify',action='store_true')
    args = ap.parse_args()
    (verify if args.verify else timings)()
