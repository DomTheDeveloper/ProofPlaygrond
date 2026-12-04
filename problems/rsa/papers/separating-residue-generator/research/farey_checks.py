"""Independent Farey geometry, collision coverage and all-input classifier checks."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
import json
from math import gcd,isqrt

from farey_generator import farey_cells, farey_window, generate_farey, integer_windows, upper_at
from generator_preprocess import parameters,ceil_root


def trial_prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))


def geometry(order):
    cells=list(farey_cells(order))
    rows=[Fraction(*row) for row,_,_ in cells]
    reference=sorted({Fraction(a,b) for b in range(1,order+1)
                      for a in range((b+1)//2,b+1)})
    assert rows==reference
    ends=[Fraction(*right) for _,_,right in cells]
    assert Fraction(*cells[0][1])==Fraction(1,2) and ends[-1]==1
    checks=Counter()
    for k,(row,left,right) in enumerate(cells):
        a,b=row
        if k:
            prev=cells[k-1]
            assert prev[2]==left
            c,d=prev[0]
            assert a*d-c*b==1 and b+d>order
        assert Fraction(*left)<=rows[k]<=Fraction(*right)
        for e,f in {left,right,row}:
            for scale in (1,3):
                p,q=e*scale,f*scale
                n=p*q
                cap=max(upper_at(n,a,b,left),upper_at(n,a,b,right))
                assert 1+isqrt(4*a*b*n-1)<=a*q+b*p<=cap
                assert upper_at(n,a,b,(e,f))==a*q+b*p
                checks["exact_endpoints_and_centers"]+=1
    for q in range(2,71):
        for p in range((q+1)//2,q+1):
            ratio=Fraction(p,q)
            k=bisect_left(ends,ratio)
            (a,b),left,right=cells[k]
            assert Fraction(*left)<=ratio<=Fraction(*right)
            lo=1+isqrt(4*a*b*p*q-1)
            hi=max(upper_at(p*q,a,b,left),upper_at(p*q,a,b,right))
            assert lo<=a*q+b*p<=hi
            checks["integer_ratios"]+=1
    return checks


def check_complete():
    counts=Counter()
    examples={}
    for n in range(2,20001):
        result=generate_farey(n)
        prime=trial_prime(n)
        assert (result["status"]=="prime")==prime, (n,result)
        if not prime:
            assert (1<result["factor"]<n and gcd(n,result["residue"])==result["factor"]
                    and result["factor"]*result["cofactor"]==n)
        counts[(result["status"],result["stage"])]+=1
        if result["stage"]=="harvey_fallback" and result["status"]=="factor":
            p,q=sorted((result["factor"],result["cofactor"]))
            assert 2*p<q
            if 'unbalanced' not in examples:
                examples['unbalanced']=dict(N=n,p=p,q=q,residue=result['residue'],
                                            farey_status=result['farey']['status'],
                                            fallback_method=result['fallback']['method'])
    assert 'unbalanced' in examples
    return {"range":[2,20000],"outcomes":{"/".join(k):v for k,v in sorted(counts.items())},
            "examples":examples}


def check_window():
    primes=[x for x in range(3,400) if trial_prime(x)]
    counts=Counter()
    for i,q in enumerate(primes):
        for p in primes[:i]:
            if 2*p<q: continue
            n=p*q
            # Public method settings are common to this entire cohort.
            result=farey_window(n,9,4,2)
            if result["status"]=="order_too_small":
                assert pow(2,result["order"],n)==1
            else:
                assert result["status"]=="factor" and gcd(n,result["residue"]) in (p,q)
            counts[result.get("method",result["status"])]+=1
    return {"farey_order":9,"m":4,"base":2,"prime_limit_exclusive":400,"outcomes":dict(counts)}


def count_bounds():
    rows=[]
    for bits in (16,32,48,64,72,80):
        n=(1<<bits)-1
        _,m=parameters(n)
        order=max(2,ceil_root(n,10))
        cells=list(integer_windows(n,order))
        g=sum(max(0,1+(hi-lo)//m) for _,_,lo,hi in cells)
        reciprocal=sum((Fraction(1,b) for _,b,_,_ in cells),Fraction(0))
        upper=len(cells)+Fraction(1+isqrt(n-1),m*(order+1)**2)*reciprocal
        assert g<=upper
        rows.append(dict(bits=bits,order=order,m=m,cells=len(cells),giants=g,
                         count_upper_floor=upper.numerator//upper.denominator))
    return rows


if __name__=="__main__":
    g=Counter()
    for order in range(2,26):
        g.update(geometry(order))
    print(json.dumps(dict(geometry=dict(g),orders_checked=[2,25],complete=check_complete(),
                          balanced=check_window(),menu_counts=count_bounds()),indent=2))
