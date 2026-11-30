"""Exhaustive small and seeded balanced tests; factors are used only to label cases."""
import csv
import json
from dataclasses import asdict
from itertools import combinations
from math import isqrt
from pathlib import Path
from random import Random
from time import perf_counter

from sympy import primerange

from eisenstein_blocks import point_scan, search
from native import native_lll

OUT=Path(__file__).parent
SEED=8051


def suite():
    rng=Random(SEED)
    pairs=[(int(p),int(q),"small-exhaustive") for p,q in combinations(primerange(5,61),2)
           if p%3==q%3]
    for bits in (8,10,12):
        group=list(map(int,primerange(1<<(bits-1),1<<bits)))
        for residue in (1,2):
            candidates=[p for p in group if p%3==residue]
            for p,q in rng.sample(list(combinations(candidates,2)),2):
                pairs.append((p,q,f"{bits}-bit primes"))
    return pairs


def main():
    rows=[]
    with native_lll() as reducer:
        for p,q,group in suite():
            n=p*q
            truth=point_scan(n,1,isqrt(n//3))
            assert len(truth)==2*(p%3==1)
            for m in (1,2,3):
                start=perf_counter()
                found,s=search(n,m,reduce_rows=reducer)
                dt=perf_counter()-start
                assert found==truth,(n,m,found,truth)
                rows.append(dict(N=n,p=p,q=q,group=group,m=m,representations=len(truth),
                                 seconds=dt,**asdict(s)))
    with (OUT/"local_trials.csv").open("w",newline="") as f:
        wr=csv.DictWriter(f,fieldnames=rows[0]);wr.writeheader();wr.writerows(rows)
    by_m={}
    for m in (1,2,3):
        b=[r for r in rows if r["m"]==m]
        by_m[m]=dict(cases=len(b),yes=sum(r["representations"]>0 for r in b),
                     no=sum(r["representations"]==0 for r in b),
                     total_seconds=sum(r["seconds"] for r in b),
                     calls=sum(r["lll_calls"] for r in b),blocks=sum(r["certified_blocks"] for r in b),
                     direct_singletons=sum(r["singleton_scans"] for r in b))
    print(json.dumps(by_m))
    (OUT/"local_summary.json").write_text(json.dumps(by_m,indent=2)+"\n")

if __name__=="__main__":main()
