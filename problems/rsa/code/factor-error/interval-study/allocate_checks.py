"""Allocate a fixed count of discriminant tests using only product geometry.

The upper bound is for the stated discrete budget menu and fixed cell slopes.
A fractional multiple-choice knapsack relaxation supplies the certificate.
"""
import csv
import gzip
import json
from fractions import Fraction
from math import fsum, log1p
from pathlib import Path
from case_audit import odds
from factor_bands import plan_halves

here = Path(__file__).resolve().parent
MENU = (0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024)


def covered(band, k):
    interval = band.covered_interval(k)
    return odds(*interval) if interval else 0


def allocate(bands, budget):
    allocations = [0]*len(bands)
    segments = []
    menu_values = []
    base = 0
    for i,band in enumerate(bands):
        points = [(k,covered(band,k)) for k in sorted({min(k,band.cost) for k in MENU})]
        menu_values.append(points)
        base += points[0][1]
        hull = []
        for k,value in points:
            while len(hull) >= 2:
                k0,v0 = hull[-2]
                k1,v1 = hull[-1]
                if (v1-v0)*(k-k1) > (value-v1)*(k1-k0):
                    break
                hull.pop()
            hull.append((k,value))
        for (k0,v0),(k1,v1) in zip(hull,hull[1:]):
            segments.append((Fraction(v1-v0,k1-k0),i,k0,k1,v1-v0))
    segments.sort(key=lambda item:item[0],reverse=True)
    left = budget
    value = base
    relaxation = Fraction(value)
    for rate,i,k0,k1,gain in segments:
        if rate == 0:
            break
        assert allocations[i] == k0
        if k1-k0 > left:
            relaxation = value + left*rate
            break
        left -= k1-k0
        value += gain
        allocations[i] = k1
        relaxation = Fraction(value)
    # Fill any leftover with admissible menu choices, preserving integer budgets.
    while left:
        best = None
        for i,points in enumerate(menu_values):
            current = allocations[i]
            current_value = dict(points)[current]
            for k,v in points:
                extra = k-current
                if 0 < extra <= left and v > current_value:
                    rate = Fraction(v-current_value,extra)
                    if best is None or rate > best[0]:
                        best = rate,i,k,extra,v-current_value
        if best is None:
            break
        _,i,k,extra,gain = best
        allocations[i] = k
        value += gain
        left -= extra
    assert value <= relaxation
    return allocations, value, relaxation


def measure(bands, allocation, *, verify):
    width = 0
    log_spans = []
    hit = None
    used = 0
    for band,k in zip(bands,allocation,strict=True):
        if verify:
            factor,count = band.test(k)
            if factor is not None:
                hit = factor
            used += count
        interval = band.covered_interval(k)
        if interval:
            lo,hi = interval
            width += odds(lo,hi)
            log_spans.append(log1p((hi-lo)/lo))
    return width,fsum(log_spans),used,hit


def run(n):
    bands = sum(plan_halves(n,1024,10,slope='tangent'),[])
    budget = 32*len(bands)
    allocation,best,upper = allocate(bands,budget)
    plain = sum(plan_halves(n,1024,10,slope='tangent',sieve=False),[])
    lo,hi = bands[0].lo,bands[-1].hi
    total = odds(lo,hi)
    out = {'total_odd':total, 'budget':budget, 'menu':MENU}
    for key,plan,alloc in [('plain_equal',plain,[32]*len(plain)),
                           ('sieved_equal',bands,[32]*len(bands)),
                           ('sieved_allocated',bands,allocation)]:
        width,log_width,used,factor = measure(plan,alloc,verify=True)
        out[key]={'odd_positions':width,'fraction_odd':width/total,
                  'fraction_log':log_width/log1p((hi-lo)/lo),'checks_used':used,'factor':factor}
    assert out['sieved_allocated']['odd_positions'] == best
    assert all(out[k]['factor'] is None for k in ('plain_equal','sieved_equal','sieved_allocated'))
    out['upper_bound_menu_floor']=upper.numerator//upper.denominator
    out['relative_gap_to_upper']=float((upper-best)/upper)
    out['allocation_histogram']={k:allocation.count(k) for k in sorted(set(allocation))}
    with gzip.open(here/'case21_allocated.csv.gz','wt',newline='') as fp:
        w=csv.writer(fp)
        w.writerow(('cell','cell_lo','cell_hi','a','b','tested','covered_lo','covered_hi'))
        for i,(band,k) in enumerate(zip(bands,allocation),1):
            interval=band.covered_interval(k)
            w.writerow((i,band.lo,band.hi,band.a,band.b,k,*(interval or ('',''))))
    return out

if __name__=='__main__':
    n=int(json.loads((here/'cases.json').read_text())['21']['N'])
    result=run(n)
    (here/'allocation.json').write_text(json.dumps(result,indent=2)+'\n')
    for key in ('plain_equal','sieved_equal','sieved_allocated'):
        print(key,result[key]['fraction_odd'],result[key]['checks_used'])
    print('gap to upper',result['relative_gap_to_upper'], 'budgets',result['allocation_histogram'])
