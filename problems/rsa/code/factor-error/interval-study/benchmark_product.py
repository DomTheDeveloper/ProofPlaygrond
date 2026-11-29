"""Verify exact factor recovery on fresh products and time equal-width products."""
import csv
import json
from math import gcd
from pathlib import Path
from statistics import median
from time import perf_counter
from range_product import (blocked_product, direct_product, factor_limits, odd_interval,
                           range_factor, _native_mul)

here = Path(__file__).resolve().parent


def full_batch(bits, count):
    rows = (here/'data'/f'products-{bits}.txt').read_text().splitlines()[:count]
    timings=[]
    results=[]
    for row in rows:
        n_hex, p_hex = row.split()
        n = int(n_hex,16)
        lo,hi = factor_limits(n,bits//2)
        start,size = odd_interval(n,lo,hi)
        t = perf_counter()
        p,q = range_factor(n,bits//2)
        elapsed = perf_counter()-t
        assert p==int(p_hex,16) and p*q==n
        timings.append(elapsed)
        results.append((n,p,q,size,elapsed))
    summary={'bits':bits,'products':len(rows),'exact':len(results),'median_s':median(timings),
             'max_s':max(timings),'median_odd_positions':median(r[3] for r in results)}
    return summary,results


def fixed_width():
    products=[64,2048]
    cases=json.loads((here/'cases.json').read_text())
    data=[]
    for bits in products:
        n=(int((here/'data'/'products-64.txt').read_text().split()[0],16)
           if bits==64 else int(cases['21']['N']))
        lo,_=factor_limits(n,bits//2)
        for width in (1<<12,1<<16,1<<20):
            start=lo|1
            times_fast=[]; times_slow=[]
            for i in range(3):
                t=perf_counter()
                fast=blocked_product(n,start,2,width)
                times_fast.append(perf_counter()-t)
                t=perf_counter()
                slow=direct_product(n,start,2,width)
                times_slow.append(perf_counter()-t)
                assert fast==slow
            data.append({'N_bits':bits,'odd_positions':width,'blocked_s':median(times_fast),
                         'sequential_s':median(times_slow),'gcd':gcd(n,fast)})
    return data


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=('factor','fixed'))
    args=parser.parse_args()
    if args.mode=='fixed':
        stats=fixed_width()
        (here/'data'/'product-widths.json').write_text(json.dumps(stats,indent=2)+'\n')
        print(stats)
    else:
        out=[]
        with (here/'data'/'exact_factors.csv').open('w',newline='') as fp:
            w=csv.writer(fp); w.writerow(('bits','N','p','q','odd_positions','seconds'))
            for bits,count in [(40,64),(48,64),(64,64),(80,4)]:
                summary,rows=full_batch(bits,count)
                w.writerows((bits,*r) for r in rows)
                out.append(summary)
                print(summary,flush=True)
        (here/'data'/'product-factors.json').write_text(json.dumps(
            {'native_packing':bool(_native_mul()),'rows':out},indent=2)+'\n')
