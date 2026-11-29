"""Cross-check sign, interval, and batch-product claims with independent arithmetic."""
from collections import Counter
from contextlib import nullcontext
from itertools import combinations
from math import isqrt
from pathlib import Path
from random import Random
import csv
import gzip
import json
from unittest.mock import patch
from factor_bands import plan_halves, sign_from_plan
from range_product import blocked_product, direct_product, range_factor
from allocate_checks import allocate, covered, MENU

here=Path(__file__).resolve().parent


def verify_small():
    primes=[x for x in range(3,256,2) if all(x%k for k in range(2,isqrt(x)+1))]
    totals=Counter()
    for p,q in combinations(primes,2):
        n=p*q
        b=p.bit_length()
        if q.bit_length()!=b or n.bit_length()!=2*b:
            continue
        sides=plan_halves(n,b,2)
        result=sign_from_plan(sides,None)
        independent_sign=(p**4 * (1<<(2*b)) > n**3)
        assert result.above==independent_sign
        assert result.factor in (None,p)
        assert range_factor(n,b)==(p,q)
        totals['full_width_semiprimes']+=1
        for side in sides:
            for band in side:
                actual=[x for x in range(band.lo,band.hi+1) if n%x==0]
                d,_=band.test()
                assert ([d] if d is not None else [])==actual
                for budget in range(min(band.cost+1,12)):
                    interval=band.covered_interval(budget)
                    found,_=band.test(budget)
                    present=interval and interval[0]<=p<=interval[1]
                    assert bool(present)==(found==p)
                    totals['partial_certificates']+=1
                totals['full_bands']+=1
    return dict(totals)


def verify_products():
    rng=Random(810729)
    total=0
    for pure in (True,False):
        with patch('range_product._native_mul',return_value=None) if pure else nullcontext():
            for i in range(100):
                n=rng.choice([13*37,2**31-1,2**61-1,101*107,101*1009,2**127-1,1000, 2**521-1])
                x=rng.randrange(-2*n,2*n)
                step=rng.choice([-7,-1,0,1,2,5])
                count=rng.choice([0,1,63,64,65,255,256,257,4095,4096,4097])
                assert blocked_product(n,x,step,count)==direct_product(n,x,step,count)
                total+=1
    return total


def audit_certificate_file(n, filename):
    """Independently check every potentially relevant integer level using only
    a necessary square condition modulo 64*3*5*7, then an exact square test.
    The planner's permitted sum classes and its covered_interval are unused.
    """
    modulus=64*3*5*7
    squares={x*x%modulus for x in range(modulus)}
    eligible_cache={}
    seen=checked=covered_count=0
    prior=0
    with gzip.open(here/filename,'rt') as fp:
        for row in csv.DictReader(fp):
            if not row['covered_lo']:
                continue
            a,b=int(row['a']),int(row['b'])
            low,high=int(row['covered_lo']),int(row['covered_hi'])
            assert prior<low<=high and int(row['cell_lo'])<=low<=high<=int(row['cell_hi'])
            prior=high
            c=4*a*b*n
            first=isqrt(c)
            if first*first<c:
                first+=1
            last=max((a*x*x+b*n)//x for x in (low,high))
            cmod=c%modulus
            if cmod not in eligible_cache:
                eligible_cache[cmod]=[s for s in range(modulus) if (s*s-cmod)%modulus in squares]
            for r in eligible_cache[cmod]:
                begin=first+(r-first)%modulus
                for s in range(begin,last+1,modulus):
                    d2=s*s-c
                    d=isqrt(d2)
                    checked+=1
                    if d*d==d2:
                        for y in (s-d,s+d):
                            x,rem=divmod(y,2*a)
                            assert rem or not low<=x<=high or n%x!=0
            covered_count+=(high+1)//2-low//2
            seen+=1
    return {'nonempty_intervals':seen,'independent_integer_square_tests':checked,
            'covered_odd':covered_count}


def verify_allocation():
    # A small exhaustive knapsack checks both the returned value and the bound.
    from itertools import product
    n=2466988879
    sides=plan_halves(n,16,1,slope="tangent")
    bands=sides[0]+sides[1]
    for budget in (0,1,4,9,23,45):
        alloc,v,ub=allocate(bands,budget)
        choices=[sorted({min(b.cost,k) for k in MENU if min(b.cost,k)<=budget}) for b in bands]
        optimum=max(sum(covered(b,k) for b,k in zip(bands,ks)) for ks in product(*choices) if sum(ks)<=budget)
        assert sum(alloc)<=budget and v<=optimum<=ub
    return True


def main():
    n=int(json.loads((here/'cases.json').read_text())['21']['N'])
    result={'small_cases':verify_small(),'modular_products_checked':verify_products(),
            'allocation_bound_verified':verify_allocation()}
    result['case21_equal']=audit_certificate_file(n,'case21_intervals.csv.gz')
    result['case21_allocated']=audit_certificate_file(n,'case21_allocated.csv.gz')
    recorded=json.loads((here/'allocation.json').read_text())
    for name,key in (('equal','sieved_equal'),('allocated','sieved_allocated')):
        assert result['case21_'+name]['covered_odd']==recorded[key]['odd_positions']
    print(json.dumps(result,indent=2))
    (here/'verification.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':
    main()
