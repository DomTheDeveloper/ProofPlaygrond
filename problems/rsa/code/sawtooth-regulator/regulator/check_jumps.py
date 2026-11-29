"""Compare the new bounds to full Pell walks, direct harmonic sums, and enumerated ideal classes."""
import json
from decimal import Context, Decimal
from fractions import Fraction
from math import isqrt
from pathlib import Path
from unittest.mock import patch
from sympy import factorint, kronecker_symbol, mobius, primerange

from class_orders import PrincipalTest, ideal_power, multiply
from giant_regulator import BabyTable, giant_regulator, reduce_product, replay_collision
from jump_eval import class_progression, evaluate
from prime_enclosure import enclose_L
from reference import regulator_product
from unit_index import divide_if_unit, gcd_distances


def overlap(first, second):
    return max(first[0], second[0]) <= min(first[1], second[1])


def test_small_cycles():
    count = class_tests = 0
    for n in range(3, 701, 4):
        if not mobius(n):
            continue
        h, tlo, thi = regulator_product(n, 110)
        oracle = Fraction(tlo)/h, Fraction(thi)/h
        reg = giant_regulator(n, 3_000, 10, 55).regulator
        assert reg[0] <= oracle[0] <= oracle[1] <= reg[1]
        (mod, residue), factors = class_progression(n, reg)
        assert h % mod == residue
        if factors:
            assert factors[0]*factors[1] == n
        if h > 1 and n <= 399:
            principal = PrincipalTest(n,reg)
            states = []
            r = isqrt(n)
            for q in primerange(3, min(r,29)+1):
                for p in range(q):
                    if p and (p*p-n)%q == 0:
                        states.append(reduce_product(n,r,p,q,None))
                        break
            for site in states:
                small = (r,1)
                for e in range(1, h+1):
                    small = multiply(n,r,small,site)
                    other = ideal_power(n,r,site,e)
                    inverse = reduce_product(n,r,-other[0],other[1],None)
                    assert principal.test(multiply(n,r,small,inverse))[0]
                    verdict, _ = principal.test(small)
                    if verdict:
                        assert h % e == 0
                        break
                else:
                    raise AssertionError('split ideal order did not divide the enumerated class number')
                class_tests += 1
        count += 1
    print('independent small Pell and ordinary class progression checks', count)
    print('split-ideal orders versus enumerated class numbers', class_tests)


def test_giant_collisions():
    records = json.loads(Path(__file__).with_name('certificates.json').read_text())['cases']
    for item, baby_steps in zip(records,(4_500,7_000)):
        n = item['n']
        oracle = (Fraction(item['regulator_lo']), Fraction(item['regulator_hi']))
        r = giant_regulator(n,baby_steps,20_000,55)
        assert r.giants > 0 and r.regulator and overlap(r.regulator,oracle)
        babies = BabyTable(n,baby_steps,68)
        assert overlap(replay_collision(n,babies,r.giants,r.baby_match,55),oracle)
        short = giant_regulator(n,baby_steps,5,55)
        assert short.regulator is None and 0 < short.lower_bound < oracle[0]
    # Force unrelated exact ideals into the same hash slot, even among small fields.
    with patch.object(BabyTable,'key',lambda self,p,q: q & 7):
        table = BabyTable(records[0]['n'],48,32)
        table.small = False
        for i in range(49):
            p,q,_ = table.recover(i)
            assert table.match(p,q) == i
        assert table.match(0,1) is None
    n = 667
    r = giant_regulator(n,300,1,80).regulator
    six = tuple(6*x for x in r)
    assert divide_if_unit(n,six,5,1) is None
    for ell in (2,3):
        expected = tuple(6*x/ell for x in r)
        assert overlap(divide_if_unit(n,six,ell,1),expected)
    assert overlap(gcd_distances(six,tuple(9*x for x in r),1),tuple(3*x for x in r))
    # Nonprincipality by a whole giant-step traversal, independently checked with a longer baby walk.
    d = 8434025231
    R = giant_regulator(d,15_000,2_000,45).regulator
    full = BabyTable(d,80_000,30)
    assert full.returned
    ptest = PrincipalTest(d,R)
    assert ptest.limit > 0
    ntests=0
    for q in primerange(3,200):
        if d%q==0:
            continue
        roots = [x for x in range(q) if (x*x-d)%q==0]
        if roots:
            site=reduce_product(d,isqrt(d),roots[0],q,None)
            assert (full.match(*site) is not None)==ptest.test(site)[0]
            ntests+=1
    print('two large first collisions, two rigorous replays, forced hash collisions, unit-index tests,',ntests,'cycle memberships')


def direct_checks():
    scale = 1 << 84
    comparisons = 0
    ctx = Context(prec=100)
    for n in (3,7,15,35,51,87,115,231,403,667,1003,1367):
        assert mobius(n)
        h,tlo,thi = regulator_product(n,90)
        root = ctx.sqrt(Decimal(n))
        exact_L = Fraction(tlo)/Fraction(ctx.next_plus(root)),Fraction(thi)/Fraction(ctx.next_minus(root))
        for xlog, blog, bins in ((10,9,64),(12,9,128),(14,10,256)):
            X, B = 1<<xlog, 1<<blog
            enclosure = enclose_L(n,blog,xlog,bins)
            smooth = rest = 0
            smooth_error = other_error = 0
            # Independent characters from SymPy, classified by the largest prime factor.
            for m in range(1,X+1,2):
                sign = int(kronecker_symbol(4*n,m))
                if not sign:
                    continue
                value = sign*(X-m)**2 * scale//(m*X*X)
                if max(factorint(m),default=1) <= B:
                    smooth += value
                    smooth_error += 1
                else:
                    rest += value
                    other_error += 1
            smooth_bounds = Fraction(smooth,scale),Fraction(smooth+smooth_error,scale)
            all_bounds = Fraction(smooth+rest,scale),Fraction(smooth+rest+smooth_error+other_error,scale)
            budget = enclosure.grid_error + enclosure.arithmetic_error
            assert max(abs(enclosure.smooth-x) for x in smooth_bounds)<=budget
            assert max(abs(rest),abs(rest+other_error)) <= enclosure.unknown_primes*scale
            assert max(abs(exact_L[0]-all_bounds[1]),abs(exact_L[1]-all_bounds[0]))<=enclosure.dirichlet_tail
            assert enclosure.lo <= exact_L[0] <= exact_L[1] <= enclosure.hi
            comparisons += 1
    print('direct finite weighted sums, smooth and rough parts, Fejer tails versus independent Pell/class enumeration',comparisons)
    r=evaluate(667,40,babies=2500,giants=20)
    assert r.get('h')==2 and 23*29==r['n']
    print('end-to-end evaluation on 667 returned h =',r['h'])
    large_class=evaluate(1028718293713907016957263,40)
    assert large_class['h']==250 and large_class['attempts'][0]['candidate_count']==93
    assert any(not row['principal'] and row['prime_ideal_norm']==7 and row['proposed_divisor']==125
               for row in large_class['ideal_tests'])
    print('end-to-end 80-bit class-group witness isolated h = 250 among 93 candidates')


if __name__=='__main__':
    test_small_cycles()
    test_giant_collisions()
    direct_checks()
