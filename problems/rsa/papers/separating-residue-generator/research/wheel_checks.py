"""Exact finite checks for maximal wheel congruences and the shared-baby solver."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import gcd, isqrt

from collision_generator import harvey_window, primitive_b_range, primitive_trace_count
from generator_preprocess import parameters
from single_class_wheel import generate_wheel, wheel_modulus, wheel_window


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def is_constant(n,a,b,modulus):
    return all((t-1)*(b*t-a*n) % modulus == 0 for t in range(1,modulus)
               if gcd(t,modulus)==1)


def local_census():
    moduli = (1,2,4,8,16,3,9,5,7,11,13,24,48,72)
    tested = 0
    class_distribution = Counter()
    for n in range(1,25):
        if gcd(n,24)>1:
            continue
        for a in range(1,25):
            for b in range(1,25):
                if gcd(a,b)>1:
                    continue
                w = wheel_modulus(n,a,b)
                assert 24%w==0
                for mod in moduli:
                    if gcd(n,mod)!=1:
                        continue
                    assert is_constant(n,a,b,mod) == (w%mod==0), (n,a,b,mod)
                    tested+=1
        dist = Counter(wheel_modulus(n,a,b) for a in range(24) for b in range(24)
                       if gcd(gcd(a,b),24)==1)
        assert sum(Fraction(count,w) for w,count in dist.items())/sum(dist.values()) == Fraction(95,288)
        if class_distribution:
            assert class_distribution==dist
        class_distribution=dist
    return dict(local_tests=tested,unit_inputs_mod24=8,primitive_class_counts=class_distribution,
                mean_inverse_wheel="95/288")


def solver_census():
    statuses=Counter()
    staged=Counter()
    for n in range(2,20001):
        record=generate_wheel(n)
        assert (record["status"]=="prime")==prime(n), n
        if record["status"]=="factor":
            d=record["factor"]
            assert 1<d<n and d*record["cofactor"]==n and gcd(record["residue"],n)==d
        statuses[record["status"]]+=1
        if record.get("wheel_fallback_order") is not None:
            staged["low_order_fallback"]+=1
    methods=Counter()
    candidates=[n for n in range(3,400,2) if prime(n)]
    for p,q in combinations(candidates,2):
        if p*8<q:
            continue
        n=p*q
        w=wheel_window(n,8,4,2)
        method=w.get("method")
        if w["status"]=="wheel_order_small":
            w=harvey_window(n,8,4,2,primitive=True)
            method="wheel_order_fallback"
        assert w["status"]=="factor" and {w["factor"],w["cofactor"]}=={p,q}
        assert gcd(n,w["residue"])==w["factor"]
        methods[method]+=1
    return dict(all_integers_through=20000,full_classifications=statuses,
                complete_extra=staged,direct_eligible_semiprime_splits=methods)


def menu(n):
    r,m=parameters(n)
    lower=1+isqrt((n-1)//r)
    upper,diff=isqrt(n-1),isqrt((n-1)//r)
    primitive_marks=wheel_marks=0
    slots=0
    slot_counts=Counter()
    for a in range(1,isqrt(r)+1):
        for b in primitive_b_range(n,r,a,lower,upper,diff):
            if gcd(a,b)!=1:
                continue
            center,plain=primitive_trace_count(n,a,b,m,diff)
            w=wheel_modulus(n,a,b)
            top=isqrt(4*a*b*n+diff*diff)
            first=center+(a*(n%w)+b-center)%w
            wc=1+(top-first)//(w*m) if first<=top else 0
            primitive_marks+=plain
            wheel_marks+=wc
            slots+=1
            slot_counts[w]+=1
    return dict(n=n,r=r,m=m,primitive_rows=slots,primitive_unrounded_wheel_counts=slot_counts,
                primitive_giants=primitive_marks,wheel_giants=wheel_marks)


if __name__=="__main__":
    n=3168138414521164122221
    print(json.dumps(dict(local=local_census(),solver=solver_census(),menu_72=menu(n)),indent=2))
