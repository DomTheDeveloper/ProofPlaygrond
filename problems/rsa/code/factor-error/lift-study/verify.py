"""Check the finite guarantee by direct enumeration, independently of the planner."""
from itertools import combinations
from functools import lru_cache
from math import prod,gcd,isqrt
from pathlib import Path
from statistics import median
import csv
import json
from local_obstruction import primes_through,stable_classes,valuation_condition
from fourier_count import cyclic_square, moment_bound, moment_mass
from layouts import local_count

HERE=Path(__file__).resolve().parent
FLAGS=(3,5,7,11,13,17)


@lru_cache(maxsize=None)
def enum_counts(m):
    units=[u for u in range(1,2*m,2) if gcd(u,m)==1]
    squares={x*x%(2*m) for x in range(2*m)}
    prime=next(p for p in primes_through(m) if m%p==0)
    extrema={}
    for n in units:
        direct={h for h in range(m) if (h*h-n)%(2*m) in squares}
        inverse={((u+(n*pow(u,-1,2*m))%(2*m))//2)%m for u in units}
        assert direct==inverse
        sign=(pow(n,(prime-1)//2,prime)==1) if prime!=2 else None
        extrema.setdefault(sign,set()).add(len(direct))
    if prime>2:
        exponent=1
        while prime**exponent<m: exponent+=1
        assert prime**exponent==m
        for sign,counts in extrema.items():
            assert counts=={local_count(prime,exponent,sign)}
    return prime,{s:max(counts) for s,counts in extrema.items()}


def audit_plan(block):
    budget=block['budget']
    entries=[]
    widths=[]
    for mask in range(64):
        def count(m):
            p,values=enum_counts(m)
            return values[bool(mask & (1<<FLAGS.index(p)))] if p in FLAGS else max(values.values())
        feasible=[]
        for a,b,k,l in block['plans']:
            mods=a+b
            assert k>=1 and l>=1 and all(gcd(m,t)==1 for m,t in combinations(mods,2))
            width=(k*l-1)*prod(mods)
            cost=k*prod(map(count,a))+l*prod(map(count,b))
            if cost<=budget and width>=block['minimum_width']: feasible.append((cost,width))
        assert feasible
        entries.append(min(cost for cost,_ in feasible))
        widths.append(max(w for _,w in feasible))
    W=min(widths)
    def cap(b):
        return 3*(1<<(b-2))-isqrt(1<<(2*b-1))
    full=max(b for b in range(2,100) if cap(b)<=W)
    first=max(b for b in range(2,100) if (cap(b)+3)//4<=W)
    return {'budget':budget,'verified_profiles':64,'layouts':len(block['plans']),
            'min_window':W,'max_min_entries_at_advertised_width':max(entries),
            'full_bits':2*full,'direction_bits':2*first}


def small_count_tests():
    tested=0
    for p in primes_through(97)[2:]:
        for n in (2,3):
            _,s=stable_classes(n,p)
            v=[int(h in s) for h in range(p)]
            w=cyclic_square(v)
            assert w==[sum(v[x]*v[(y-x)%p] for x in range(p)) for y in range(p)]
            # Compare the eighth convolution with three slow independent squares.
            for _ in range(3): v=[sum(v[x]*v[(y-x)%p] for x in range(p)) for y in range(p)]
            B=moment_bound(p,s)
            assert B==len(s) or 2*B**16 >= p*sum(t*t for t in v)-len(s)**16
            tested+=1
    # Exhaust all starts in one period for smaller examples of the Fourier count.
    for n in (323,221):
        ps=(5,7,11)
        M=prod(ps)
        c=[stable_classes(n,p)[1] for p in ps]
        acceptable=set(h for h in range(M) if all(h%p in r for p,r in zip(ps,c)))
        R=prod(map(len,c))
        err=prod(p*moment_bound(p,r)+len(r) for p,r in zip(ps,c))
        assert len(acceptable)==R
        for W in (M*1000+159, M*4000+329):
            blocks,tail=divmod(W,M)
            bound=(W*R-(1+M.bit_length())*err)//M
            assert bound>0
            for a in range(M):
                actual=blocks*R+sum((a+i)%M in acceptable for i in range(tail))
                assert actual>=bound
                tested+=1
    return tested


def audit_fourier(n, halves):
    certificate=json.loads((HERE/'fourier_survivors.json').read_text())
    scale=certificate['coefficient_scale']
    checkpoints={row['last_prime']:row for key,row in certificate.items()
                 if key.startswith('scaled_through_') or key=='last_scaled_certificate'}
    last=max(checkpoints)
    primes=primes_through(last)
    assert [row[0] for row in certificate['local_bounds']]==primes[2:]
    # Enumerate both small-prime progressions without the CRT constructor.
    anchors=[h for h in range(192) if h%64 in (5,59) and h%3==0]
    length_totals=[sum((hi-1-h)//192-(lo-1-h)//192 for h in anchors) for lo,hi in halves]
    period=classes=scaled_error=scale_power=1
    for p,count,_,_,bound in certificate['local_bounds']:
        squares={k*k%p for k in range(1,p)}
        residues=[h for h in range(p) if (h*h-n)%p in squares]
        assert count==len(residues) and n%p
        adjustment=scale*int(n%p in squares)
        weil_valid=bound>=adjustment and (bound-adjustment)**2>=scale**2*p
        assert bound>=scale*count or weil_valid or bound**16>=moment_mass(p,residues)*scale**16
        period*=p
        classes*=count
        scaled_error*=p*bound+scale*count
        scale_power*=scale
        if p in checkpoints:
            const=1+(7*period.bit_length()+9)//10
            lower=[(L*classes*scale_power-len(anchors)*const*scaled_error)//(period*scale_power)
                   for L in length_totals]
            assert lower==checkpoints[p]['guaranteed_survivors'] and min(lower)>0
    return len(primes)


def audit_scores():
    directory=HERE/'data'
    distinct=set()
    sources={}
    for path in sorted(directory.glob('*.txt')):
        rows=[tuple(int(cell,16) for cell in line.split()) for line in path.read_text().splitlines()]
        factors=dict(rows)
        assert len(rows)==len(factors) and distinct.isdisjoint(factors)
        distinct.update(factors)
        sources[path.stem]=factors
    for path in sorted(directory.glob('*.json')):
        meta=json.loads(path.read_text())
        bits=meta['bits']
        prefix='replication' if 'resized' in meta['results'] else 'fresh'
        labels=sources[f'{prefix}-{bits}']
        with path.with_suffix('.csv').open(newline='') as stream:
            records=list(csv.DictReader(stream))
        assert len(labels)==meta['cases']
        for mode,summary in meta['results'].items():
            rows=[r for r in records if r['mode']==mode]
            assert len(rows)==len(labels) and {int(r['N_hex'],16) for r in rows}==labels.keys()
            for row in rows:
                n=int(row['N_hex'],16)
                p=labels[n]
                assert n%p==0 and p<n//p and n.bit_length()==bits
                assert p.bit_length()==(n//p).bit_length()==bits//2
                if row['p']: assert int(row['p'])==p
                if row['above']: assert row['above']==str((p**4<<bits)>n**3)
            assert sum(bool(r['p']) for r in rows)==summary['pairs']
            assert sum(bool(r['above']) for r in rows)==summary['directions']
            assert max(int(r['entries']) for r in rows)==summary['entries_max']<=meta['budget']
            assert median(float(r['seconds']) for r in rows)==summary['median_s']
    return len(distinct)


def main():
    fixed=json.loads((HERE/'portfolios.json').read_text())
    verified=[audit_plan(row) for row in fixed]
    small=small_count_tests()
    n=int(json.loads((HERE.parent/'interval-study'/'cases.json').read_text())['21']['N'])
    explicit=json.loads((HERE/'local_survivors.json').read_text())
    for row in explicit['halves']:
        h=row['explicit_nonsquare_H']
        assert row['low_H_inclusive']<=h<row['high_H_exclusive']
        d=h*h-n
        assert isqrt(d)**2!=d and all(valuation_condition(d,p) for p in primes_through(explicit['last_prime']))
    halves=[(r['low_H_inclusive'],r['high_H_exclusive']) for r in explicit['halves']]
    report={'finite_guarantees':verified,'small_convolution_and_interval_checks':small,
            'all_explicit_witnesses_verified':True,'scaled_count_verified_primes':audit_fourier(n,halves),
            'distinct_products_in_verified_full_width_datasets':audit_scores()}
    (HERE/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
