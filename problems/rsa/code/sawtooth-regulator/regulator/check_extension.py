"""Cross-check the regulator, class number, character sieve and parity calculations."""
import argparse
import json
from decimal import Context, Decimal, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter

from sympy import mobius, primerange
from class_regulator import class_regulator, decimal_endpoint, fundamental_regulator, pell_numerator
from fast_eval import enclose, get_moment_function, kronecker
from large_bounds import prefix_bounds
from moment_parity import factor_with_parity, first_fixed_block, residue_from_moments
from reference import fundamental_unit, reduced_class_number
from unit_relation import regulator_multiple

HERE = Path(__file__).resolve().parent
CASES = [(215291560049347, 500, 20000), (53554836153536339, 2000, 400000)]


def small_tests():
    rng = Random(20261128)
    sieve_tests = 0
    for disc in (5, 8, 13, 17, 21, 28, 60, 2668, 4*CASES[0][0]):
        native, _ = get_moment_function(disc, False, 2_000)
        pure, _ = get_moment_function(disc, True)
        for degree in (0, 1, 5, 11, 17):
            for a in (1, 147, 81, 992, 4_777, rng.randrange(1,3_000)):
                b = a+rng.randrange(2,80)
                assert tuple(native(a,b,degree)) == tuple(pure(a,b,degree))
                sieve_tests += 1
    print('direct integer moment comparisons:', sieve_tests, flush=True)

    count = 0
    ctx = Context(prec=190)
    down = Context(prec=190, rounding=ROUND_FLOOR)
    up = Context(prec=190, rounding=ROUND_CEILING)
    for n in range(3, 1200, 4):
        if not mobius(n):
            continue
        reg, h = class_regulator(n, 40, 1_000_000, 10_000)
        x,y = fundamental_unit(n)
        assert x*x-n*y*y == 1
        root = ctx.sqrt(Decimal(n))
        eps_lo = down.add(x, down.multiply(y, ctx.next_minus(root)))
        eps_hi = up.add(x, up.multiply(y, ctx.next_plus(root)))
        lo = ctx.next_minus(ctx.ln(eps_lo))
        hi = ctx.next_plus(ctx.ln(eps_hi))
        assert reg.lo <= Fraction(lo) <= Fraction(hi) <= reg.hi
        assert h.h == reduced_class_number(n)
        # Check incomplete prefixes on both sides of the midpoint against the exact integer x.
        for steps in {1,max(1,reg.period//2-1),reg.period//2,reg.period,reg.period+1}:
            bounds = prefix_bounds(n, steps)
            assert (1 << bounds['fundamental_numerator_exponent']) <= x
            assert bounds['period_strict_lower'] < reg.period
            assert bounds['R_strict_lower'] < reg.hi
            assert bounds['T_upper'] >= h.h*reg.hi
        count += 1
    print('independent class counts and Pell/log comparisons:',count, flush=True)
    wide = (1<<67)+1
    n = wide*wide+2  # [wide; overline(wide, 2*wide)], and the arithmetic works in this order
    lo,hi,shift,period,central = pell_numerator(n,200,4)
    assert period == 2 and central == 2 and lo << shift <= wide*wide+1 <= hi << shift

    factors = 0
    for p,q in combinations(primerange(3,200),2):
        n = p*q
        def oracle(a,b):
            return sum(kronecker(4*n,i) for i in range(a,b))
        result = factor_with_parity(n,oracle)
        assert (result.p,result.q) == (p,q)
        assert result.queries <= 2*n.bit_length()
        factors += 1
    print('odd semiprimes recovered from parity answers:',factors,flush=True)

    binomial_tests = 0
    for degree in range(1,25):
        for a in (101,102,431,432):
            b = a+75
            odds = list(range(a+(1-a)%2,b,2))
            skipped = rng.choice(odds)
            signs = {i:rng.choice((-1,1)) for i in odds if i!=skipped}
            sums = [sum(v*(i-a)**j for i,v in signs.items()) for j in range(degree+1)]
            residue, modulus = residue_from_moments(a,b,sums)
            assert skipped % modulus == residue
            binomial_tests+=1
    print('single-zero residue checks:',binomial_tests,flush=True)
    try:
        fundamental_regulator(667,40,max_steps=3)
    except ValueError:
        pass
    else:
        raise AssertionError('a truncated period was accepted')


def fresh_tests():
    rng = Random(971532)
    cases = []
    for bits in (22,28,34,40):
        size = bits//2
        pool = list(primerange(3*(1 << (size-2)),1 << size))
        ppool = [p for p in pool if p%4==1]
        qpool = [q for q in pool if q%4==3]
        for _ in range(3):
            n = rng.choice(ppool)*rng.choice(qpool)
            reg,h = class_regulator(n,50,15_000_000,15_000_000)
            control = enclose(4*n,2,max_terms=15_000_000,use_sieve=False)
            denom = 1<<control['scale']
            assert Fraction(control['lo'],denom) <= h.h*reg.lo <= h.h*reg.hi <= Fraction(control['hi'],denom)
            cases.append([n,n.bit_length(),h.h,reg.period])
    print('seeded holdouts versus the original analytic backend (N,bits,h,period):',json.dumps(cases),flush=True)


def experiments(include_timings):
    out = {'squarefree_input_promise':True,'absolute_decimal_digits_requested':145,'cases':[]}
    for n,bound,span in CASES:
        start=perf_counter()
        reg,h=class_regulator(n,145,max_indices=250_000_000)
        duration=perf_counter()-start
        distance,_ = regulator_multiple(n,bound,span)
        lower_m = -(-Fraction(distance.lower)//reg.hi)
        upper_m = Fraction(distance.upper)//reg.lo
        assert lower_m == upper_m and lower_m > 0
        factor = gcd(reg.central_norm,n)
        assert 1 < factor < n and n%factor == 0
        item = dict(n=n, h=h.h, m=lower_m, T_over_U=str(Fraction(h.h,lower_m)),
                    regulator_lo=str(reg.lo), regulator_hi=str(reg.hi),
                    T_lo=str(h.h*reg.lo), T_hi=str(h.h*reg.hi),
                    T_width=str(h.h*(reg.hi-reg.lo)), period=reg.period,
                    central_norm=reg.central_norm, factor_pair=[factor,n//factor],
                    U_lo=str(distance.lower),U_hi=str(distance.upper),
                    coarse_T_lo=str(h.analytic_lo),coarse_T_hi=str(h.analytic_hi),
                    signed_endpoint=h.endpoint, absolute_error_one_cutoff=h.cutoff,
                    seconds=round(duration,4), T_prefix=str(decimal_endpoint(h.h*reg.lo,45,False)))
        # These reference endpoints come from completed runs of the earlier evaluator.
        if n == CASES[0][0]:
            lines = (HERE/'refinement.txt').read_text().splitlines()
            ref_lo = Fraction(next(v.split(': ',1)[1] for v in lines if v.startswith('Lower bound')))
            ref_hi = Fraction(next(v.split(': ',1)[1] for v in lines if v.startswith('Upper bound')))
        else:
            lines = (HERE/'full_56_check.txt').read_text().splitlines()
            ref_lo = Fraction(next(v.split(': ',1)[1] for v in lines if v.startswith('hR lower')))
            ref_hi = Fraction(next(v.split(': ',1)[1] for v in lines if v.startswith('hR upper')))
        assert ref_lo <= h.h*reg.lo <= h.h*reg.hi <= ref_hi
        item['inside_reference_enclosure'] = True
        out['cases'].append(item)
    n=CASES[0][0]
    moment,_ = get_moment_function(4*n,False)
    probe = factor_with_parity(n,lambda a,b:moment(a,b,0)[0])
    out['parity_48']=vars(probe)
    out['fixed_block_48']=first_fixed_block(n)
    out['large_input']=prefix_bounds(int((HERE/'example15.txt').read_text()),1_000_000)
    if include_timings:
        measurements=dict(original_analytic=[],sieved_analytic=[],class_regulator=[])
        exact = None
        for order in [('original_analytic','sieved_analytic','class_regulator'),
                      ('class_regulator','original_analytic','sieved_analytic'),
                      ('sieved_analytic','class_regulator','original_analytic')]:
            for method in order:
                start=perf_counter()
                if method=='class_regulator':
                    r,c=class_regulator(n,145)
                    assert c.h==2
                else:
                    v=enclose(4*n,0,max_terms=70_000_000,use_sieve=(method=='sieved_analytic'))
                    pair=v['lo'],v['hi'],v['scale']
                    if exact is not None:
                        assert pair==exact
                    exact=pair
                measurements[method].append(round(perf_counter()-start,4))
        assert Fraction(exact[0], 1<<exact[2]) <= c.h*r.lo <= c.h*r.hi <= Fraction(exact[1],1<<exact[2])
        out['wall_seconds_48']=measurements
        out['median_seconds_48']={name:median(times) for name,times in measurements.items()}
    print(json.dumps(out,indent=2))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--experiments',action='store_true')
    ap.add_argument('--timings',action='store_true',help='include three same-host runs per method')
    args=ap.parse_args()
    if args.experiments or args.timings:
        experiments(args.timings)
    else:
        small_tests()
        fresh_tests()
