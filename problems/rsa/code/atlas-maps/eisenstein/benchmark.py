from itertools import combinations
from math import gcd,isqrt
from random import Random
from time import perf_counter
from pathlib import Path
import csv,json
from sympy import primerange, isprime, factorint
from minus3 import eisenstein, factor_from_reps, split_certificate, _threes

rng=Random(8051)
out=Path(__file__).parent
rows=[]
def sample_prime(bits,residue):
    while True:
        x=rng.randrange(1<<(bits-1),1<<bits)|1
        if x%3==residue and isprime(x):return x

def run(p,q,group,base_counts=False):
    n=p*q; expected=(p%3==1)
    t=perf_counter()
    reps,nt=eisenstein(n,all_reps=False)
    seconds=perf_counter()-t
    assert bool(reps)==expected
    t=perf_counter()
    z=split_certificate(n)
    cert_seconds=perf_counter()-t
    assert z is None or (expected and z!=1 and pow(z,3,n)==1)
    g=gcd(p-1,q-1)
    g0=g//3**_threes(g)
    positives=g*g-g0*g0
    if base_counts:
        exhaustive=sum(split_certificate(n,[a]) is not None for a in range(1,n) if gcd(a,n)==1)
        assert positives==exhaustive
    allr,tests=eisenstein(n,all_reps=True)
    assert len(allr)==2*expected
    if allr: assert factor_from_reps(n,allr)==tuple(sorted((p,q)))
    t=perf_counter()
    fac=factorint(n)
    factor_seconds=perf_counter()-t
    assert sorted(fac)==sorted((p,q))
    rows.append(dict(group=group,n=n,p=p,q=q,split=int(expected),decision_tests=nt,
      full_tests=tests,unsieved_full_tests=isqrt(n//3),certificate=int(z is not None),
      single_base_hit_probability=positives/((p-1)*(q-1)),norm_ms=1000*seconds,
      certificate_ms=1000*cert_seconds,factorint_ms=1000*factor_seconds))

for p,q in combinations(map(int,primerange(5,512)),2):
    if p%3==q%3:run(p,q,'all_primes_below_512',p<40 and q<40)
for bits in (12,16,20,24):
    for residue in (1,2):
        for j in range(12):
            p=sample_prime(bits,residue);q=sample_prime(bits,residue)
            while p==q:q=sample_prime(bits,residue)
            run(p,q,f'{bits}-bit primes')
with (out/'trials.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
from statistics import median
summary=[]
for g in dict.fromkeys(r['group'] for r in rows):
    b=[r for r in rows if r['group']==g]
    summary.append(dict(group=g,total=len(b),split=sum(r['split'] for r in b),cert=sum(r['certificate'] for r in b),
        full_square_tests=sum(r['full_tests'] for r in b),unfiltered=sum(r['unsieved_full_tests'] for r in b),
        decision_median_ms=median(r['norm_ms'] for r in b),factorint_median_ms=median(r['factorint_ms'] for r in b)))
print(json.dumps(summary,indent=2))
(out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
