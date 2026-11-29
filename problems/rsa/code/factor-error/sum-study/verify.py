"""Independent domain, boundary, collision, signed-offset and finite-bound checks."""
import json
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path
from statistics import median
from time import perf_counter
from signed_offset import read_offset
from sum_search import balanced_domain, exclude, midpoint_direction, plan_window, search
from uniform import LAYOUTS,guarantee,solve

here=Path(__file__).resolve().parent


def small():
    primes=[p for p in range(3,256,2) if all(p%d for d in range(2,isqrt(p)+1))]
    cases=intervals=readings=certificates=0
    for p,q in combinations(primes,2):
        n=p*q
        b=p.bit_length()
        if b!=q.bit_length() or n.bit_length()!=2*b: continue
        cases+=1
        lower,upper,split=balanced_domain(n,b)
        h=(p+q)//2
        assert lower<=h<upper
        actual=(p**4 << (2*b))>n**3
        assert actual==(h<split)
        for g in (h-n.bit_length()+1,h-1,h,h+1,h+n.bit_length()-1):
            val=read_offset(n,g)
            assert val and (val.offset,val.p,val.q)==(h-g,p,q)
            readings+=1
        for radius in (1,4):
            for anchor in set([lower,max(lower,h-2),h,h+1]):
                plan=plan_window(n,radius,24)
                end=anchor+min(radius,plan.width)
                for base in (1,2):
                    # Every exponent has the same fingerprint at zero bits.
                    v=search(n,anchor,radius,plan,base=base,fingerprint_bits=0)
                    active=anchor<=h<end
                    assert (v.p is not None)==active
                    if active: assert (v.p,v.q)==(p,q)
                e=exclude(n,anchor,radius,plan,base=2,fingerprint_bits=2)
                if e.disjoint:
                    assert not anchor<=h<end
                    certificates+=1
                intervals+=1
    return {'distinct_equal_bit_full_width_semiprimes':cases,'shifted_windows':intervals,
            'forced_collision_recoveries_checked_at_two_bases':2*intervals,
            'small_disjointness_certificates_checked':certificates,'exact_signed_error_checks':readings}


def uniform_holdout():
    out=[]
    for b,budget in ((90,65536),(94,65536),(110,1048576),(114,1048576)):
        raw=(here/'data'/f'uniform-{b}.txt').read_text().splitlines()
        decisions=[]
        for row in raw:
            n_hex,_=row.split()
            n=int(n_hex,16)
            t0=perf_counter()
            sign,p,cost=solve(n,b//2,budget)
            decisions.append((sign,p,cost,perf_counter()-t0))
        claimed=guarantee(budget)
        for row,(sign,p,cost,_) in zip(raw,decisions):
            n,saved=(int(s,16) for s in row.split())
            assert p is None or p==saved
            assert cost<=claimed['worst_case_list_entries']
            assert sign==((saved**4 << b)>n**3)
            if b<=claimed['guaranteed_product_bits']: assert p==saved
        out.append({'bits':b,'count':len(decisions),'exact':sum(d[1] is not None for d in decisions),
                    'certified_directions':sum(d[0] is not None for d in decisions),
                    'max_entries_used':max(d[2] for d in decisions),'median_seconds':median(d[3] for d in decisions)})
    return out


def case_check():
    p=json.loads((here/'case21-16777216.json').read_text())
    q=json.loads((here/'independent-case21.json').read_text())
    assert p['result']['disjoint'] and q['common_fingerprints']==0
    assert p['covered_H']==q['covered_H'] and p['gap_at_least']==q['gap_at_least']
    return {'both_windows_and_gap_agree':True,'primary_entries':p['result']['baby_entries']+p['result']['giant_lookups'],
            'independent_entries':q['baby_entries']+q['giant_lookups']}


if __name__=='__main__':
    results={'small':small(),'finite_bound_holdout':uniform_holdout(),'case21':case_check()}
    (here/'verification.json').write_text(json.dumps(results,indent=2)+'\n')
    print(results)
