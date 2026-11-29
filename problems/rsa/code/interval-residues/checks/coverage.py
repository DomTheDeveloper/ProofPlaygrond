"""Verify the exact coverage bounds and the level counts on independent small unit groups."""
import json
from itertools import combinations
from math import gcd, prod
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]


def small():
    tested=0
    for ell,h in ((3,1),(3,2),(3,3),(5,2),(7,2),(11,1)):
        m=ell**h
        units=[a for a in range(m) if a%ell]
        for u,v in combinations(units,2):
            if (u-v)%ell==0:
                continue
            weights=[gcd(m,(x-u)*(x-v)) for x in units]
            assert sum(weights)==(1+2*h)*len(units)
            for k in range(1,h+1):
                assert sum(w%ell**k==0 for w in weights)==2*ell**(h-k)
            tested+=1
    m=3**2*5**2
    xs=[x for x in range(m) if gcd(m,x)==1]
    score=[gcd(m,(x-1)*(x-2)) for x in xs]
    assert sum(score)==len(xs)*25
    return tested


def main():
    panels=json.loads((ROOT/'data/unsigned.json').read_text())
    table={}
    for key,rows in panels.items():
        moduli=sorted(ell**h for ell,h,*_ in rows)
        threshold=prod(moduli[:-8])
        mean=prod(1+2*h for _,h,*_ in rows)
        bits=(threshold//mean).bit_length()-1
        assert 2**bits*mean<threshold<=2**(bits+1)*mean
        table[key]=dict(threshold_bits=threshold.bit_length(),mean_bits=mean.bit_length(),
                        strictly_more_than_two_to=bits)
    results=dict(two_root_pairs_exhausted=small(),coverage=table)
    (ROOT/'checks/coverage.json').write_text(json.dumps(results,indent=2)+'\n')
    print(results,flush=True)


if __name__=="__main__":
    main()
