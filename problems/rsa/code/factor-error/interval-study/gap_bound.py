"""Certify a lower bound for q-p by exhausting locally possible factor sums."""
import json
from bisect import bisect_left
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter
from factor_bands import ceil_sqrt

here=Path(__file__).resolve().parent


def sum_classes(n):
    modulus,residues=1,[0]
    for m in (64,9,5,7,11,13,17):
        if gcd(n,m)!=1:
            continue
        local={(u+n*pow(u,-1,m))%m for u in range(1,m) if gcd(u,m)==1}
        inv=pow(modulus,-1,m)
        residues=[r+modulus*(((s-r)*inv)%m) for r in residues for s in local]
        modulus*=m
    return modulus,sorted(residues)


def lower_gap(n, budget):
    if n<3 or n%2==0 or budget<0:
        raise ValueError("expected an odd N >= 3 and a nonnegative test budget")
    t0=perf_counter()
    modulus,residues=sum_classes(n)
    t1=perf_counter()
    first=ceil_sqrt(4*n)
    quotient,remainder=divmod(first,modulus)
    rank=quotient*len(residues)+bisect_left(residues,remainder)
    def level(i):
        q,j=divmod(rank+i,len(residues))
        return q*modulus+residues[j]
    term=4*n
    for i in range(budget):
        s=level(i)
        d2=s*s-term
        d=isqrt(d2)
        if d*d==d2 and (s-d)%2==0:
            p=(s-d)//2
            if p>1 and n%p==0:
                return {'factor':p,'partner':n//p,'levels_tested':i+1}
    s=level(budget)
    delta=s*s-term
    gap=ceil_sqrt(delta)
    pmax=(s-gap)//2
    return {'factor':None,'levels_tested':budget,'wheel_modulus':modulus,
            'eligible_residues':len(residues),'first_untested_sum':s,
            'ordinary_fermat_positions_settled':(s+1)//2-ceil_sqrt(n),
            'minimum_even_gap':gap+gap%2,'upper_bound_smaller_factor':pmax-(pmax%2==0),
            'setup_s':t1-t0,'checking_s':perf_counter()-t1}


if __name__=='__main__':
    assert lower_gap(43811,1000)['factor']==193
    n=int(json.loads((here/'cases.json').read_text())['21']['N'])
    result=lower_gap(n,1_000_000)
    print(json.dumps(result,indent=2))
    (here/'gap_result.json').write_text(json.dumps(result,indent=2)+'\n')
