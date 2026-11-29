"""Exhaust small prime pairs and run additional, blinded size-boundary checks."""
import csv
import json
import subprocess
import sys
from itertools import combinations
from pathlib import Path
from random import Random
from sympy import isprime
from solve import domain,solve,advertised_width,total_width_bound

HERE=Path(__file__).resolve().parent


def universal_sizes(budget,gap):
    W=advertised_width(budget)
    totals=[]
    for length in range(5,155):
        b=(length+1)//2
        divisor=4 if length%2==0 else 8
        bound=total_width_bound(b) if gap==0 else ((1<<b)+divisor-1)//divisor
        totals.append((length,bound))
    return [next(length for length,width in totals if width>k*W)-1 for k in (1,4)]


def exhaust():
    primes=[p for p in range(3,512,2) if isprime(p)]
    count=0
    for p,q in combinations(primes,2):
        for gap in (0,1):
            if q.bit_length()-p.bit_length()>gap: continue
            n=p*q
            d=domain(n,gap)
            h=(p+q)//2
            assert d.start<=h<d.stop and d.stop-d.start<=d.width_bound
            assert d.above(n,p)==(h<d.split)
            if d.above(n,p): assert h<d.start+(d.width_bound+3)//4
            count+=1
    return count


def run(size,delta,budget,count):
    # Choose the appropriate factor bit lengths for this parity and gap.
    b=(size+1)//2
    small,large=(b,b) if delta==0 else ((b,b+1) if size%2==0 else (b-1,b))
    rng=Random(2843921+3*size+delta)
    def sample(bits):
        while True:
            v=rng.getrandbits(bits)|(1<<(bits-1))|1
            if isprime(v): return v
    pairs=[]
    while len(pairs)<count:
        p,q=sorted((sample(small),sample(large)))
        if p!=q and (p*q).bit_length()==size: pairs.append((p,q))
    inputs=[p*q for p,q in pairs]
    decisions=[solve(n,budget,delta) for n in inputs]
    data=[]
    full,onebit=universal_sizes(budget,delta)
    for (p,q),(f,sign,work) in zip(pairs,decisions):
        d=domain(p*q,delta)
        assert f is None or f==p and f*(p*q//f)==p*q
        assert sign is None or sign==d.above(p*q,p)
        assert size>full or f==p
        assert size>onebit or sign is not None
        data.append((p*q,p,q,f,sign,work))
    with (HERE/'data'/f'boundary-{size}-gap-{delta}.csv').open('w',newline='') as out:
        w=csv.writer(out); w.writerow(['N','p','q','found','above','entries']); w.writerows(data)
    return {'bits':size,'factor_bit_gap':delta,'cases':count,'pairs':sum(r[3] is not None for r in data),
            'directions':sum(r[4] is not None for r in data),'max_entries':max(r[5] for r in data)}


if __name__=='__main__':
    if len(sys.argv)>1:
        size,gap,budget=map(int,sys.argv[1:])
        print(json.dumps(run(size,gap,budget,20)))
        raise SystemExit
    report={'exhaustive_domain_checks':exhaust(),
            'guarantees':{str(B):{str(g):universal_sizes(B,g) for g in (0,1)} for B in (65536,1048576)},
            'boundary_runs':[]}
    for size,delta,budget in ((91,0,65536),(87,1,65536),(91,1,65536),(111,0,1048576),(115,0,1048576),
                              (107,1,1048576),(111,1,1048576),(106,1,1048576)):
        args=[sys.executable,__file__,str(size),str(delta),str(budget)]
        result=json.loads(subprocess.check_output(args,text=True))
        report['boundary_runs'].append(result)
        print(result,flush=True)
    (HERE/'domain_checks.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report)
