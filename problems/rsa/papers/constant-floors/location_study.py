"""Measure midpoint intervals on supplied disposable pairs. Never searches for factors.

Run with a pairs.csv from the companion experiment (cohort,id,N,p,q).
Pass --fresh to generate validation and planted control cohorts.
"""
import argparse
import csv
from functools import lru_cache
from math import isqrt
from pathlib import Path
from statistics import mean, median

LOW = 1 << 511
PREFIX = 3 << 510
UPPER = (1 << 512)-1


def width(n, lower):
    start = isqrt(n)+1
    cap = min(UPPER, n//lower)
    if cap < start:
        return 0
    return (cap*cap+n)//(2*cap)-start+1


def measure(cohort, n, p, q):
    assert n == p*q and p>q and p.bit_length()==q.bit_length()==512
    start = isqrt(n)+1
    mid = (p+q)//2
    wide, tight = width(n,LOW), width(n,PREFIX)
    assert start <= mid < start+wide
    assert (q>=PREFIX) == (mid<start+tight)
    # Encode both errors in units of the same wider interval.
    cut = (wide-tight)/wide
    y = (mid-start)/wide
    return (cohort, int(q>=PREFIX), cut, y, int(mid<start+tight),
            (mid-start)/tight if tight else None)


def summarize(rows):
    n=len(rows)
    reduced=[x[2] for x in rows if x[2]>0]
    valid=[x for x in rows if x[1]]
    return dict(n=n,covered=sum(x[4] for x in rows),reduced=len(reduced),
                mean_cut=mean(x[2] for x in rows),
                median_changed_cut=median(reduced) if reduced else None,
                wide_quarter_MAE=mean(abs(x[3]-.25) for x in rows),
                tight_quarter_MAE=mean(abs(x[3]-(1-x[2])*.25) for x in rows),
                tight_first_quarter=sum(x[5]<=.25 for x in valid) if valid else 0)


@lru_cache(None)
def allowed_residues(ell, residue):
    squares={i*i%ell for i in range(ell)}
    return tuple(i for i in range(ell) if (i*i-residue)%ell in squares)


def prefix_counts(n, p, q):
    # Count square tests through a *known* planted midpoint, including the hit.
    # Only the first few thousand consecutive positions are used in this cohort.
    start=isqrt(n)+1
    stop=(p+q)//2
    assert 0 <= stop-start < 32768
    mods=(16,9,5,7,11,13)
    masks=[set(allowed_residues(m,n%m)) for m in mods]
    counts=[0,0,0]
    for x in range(start,stop+1):
        if all(x%m in s for m,s in zip(mods[:4],masks[:4])):
            counts[0]+=1
            if x%11 in masks[4]:
                counts[1]+=1
                if x%13 in masks[5]:
                    counts[2]+=1
    return counts


def fresh():
    from secrets import randbits
    from cryptography.hazmat.primitives.asymmetric import rsa
    from sympy import nextprime
    for _ in range(512):
        vals=rsa.generate_private_key(public_exponent=65537,key_size=1024).private_numbers()
        p,q=sorted((vals.p,vals.q),reverse=True)
        yield 'fresh-standard',p*q,p,q
    for _ in range(128):
        q=int(nextprime((7<<509)|randbits(509)))
        p=int(nextprime(q+(1<<263)+randbits(263)))
        yield 'fresh-gap264',p*q,p,q


def read_pairs(path):
    with open(path) as f:
        for r in csv.DictReader(f):
            yield r['cohort'],int(r['N']),int(r['p']),int(r['q'])


def report(groups, ranks):
    for name,rows in groups.items():
        print(name,summarize(rows))
    for name,group in ranks.items():
        print(name,'within 32 square tests / median ranks',
              [(sum(c[i]<=32 for c in group),median(c[i] for c in group)) for i in range(3)])
    if 'standard' in groups and 'fresh-standard' in groups:
        alpha = median(row[3] for row in groups['standard'])
        error = mean(abs(row[3]-alpha) for row in groups['fresh-standard'])
        print('Fitted broad fraction and fresh mean absolute error:',alpha,error)


def replay(path):
    groups,ranks={},{}
    with open(path) as f:
        for item in csv.DictReader(f):
            name=item['cohort']
            fields=(name,int(item['in_prefix']),float(item['width_removed']),
                    float(item['midpoint_in_wide_interval']),int(item['covered']),
                    float(item['midpoint_in_tight_interval']) if item['midpoint_in_tight_interval'] else None)
            groups.setdefault(name,[]).append(fields)
            if item['rank5040']:
                ranks.setdefault(name,[]).append(tuple(int(item[k]) for k in
                      ('rank5040','rank55440','rank720720')))
    report(groups,ranks)


def run(pairs, output):
    groups={}
    with open(output,'w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('cohort','in_prefix','width_removed','midpoint_in_wide_interval',
                    'covered','midpoint_in_tight_interval','rank5040','rank55440','rank720720'))
        ranks={}
        for name,n,p,q in pairs:
            row=measure(name,n,p,q)
            groups.setdefault(name,[]).append(row)
            if name in ('close-264','fresh-gap264'):
                counts=prefix_counts(n,p,q)
                ranks.setdefault(name,[]).append(counts)
            else:
                counts=(None,None,None)
            w.writerow((*row,*counts))
    report(groups,ranks)


if __name__=='__main__':
    import itertools
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs',type=Path)
    parser.add_argument('--fresh',action='store_true')
    parser.add_argument('--output',type=Path)
    parser.add_argument('--replay',type=Path)
    args=parser.parse_args()
    if args.replay:
        if args.pairs or args.fresh or args.output:
            parser.error('--replay is used alone')
        replay(args.replay)
        raise SystemExit(0)
    if not args.output:
        parser.error('--output is required for a new measurement')
    if not args.pairs and not args.fresh:
        parser.error('supply --pairs or --fresh')
    run(itertools.chain(read_pairs(args.pairs) if args.pairs else (),
                        fresh() if args.fresh else ()),args.output)
