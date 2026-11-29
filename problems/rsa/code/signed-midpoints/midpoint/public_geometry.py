"""Certify interval directions and lower bounds for local trace tests on the fixed study data."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, log2, prod
from pathlib import Path
from statistics import median
import json

from joint_characters import prime_list

ROOT=Path(__file__).resolve().parent
PS=prime_list(759)


def read(name):
    return json.loads((ROOT/name).read_text())


def bits_summary(values):
    vals=sorted(values)
    return {"minimum":float(vals[0]),"median":float(median(vals)),"maximum":float(vals[-1])}


def first_cuts(n):
    r=isqrt(n);u=(1<<((n.bit_length()+1)//2))-1
    distance=u-r
    d1=isqrt(distance);t1=r+d1
    t2=r+isqrt((d1+1)*distance)
    return r,u,(r+1+u)//2,t1,t2


def half_limit(n,t):
    return (t*t+n)//(2*t)


@lru_cache(maxsize=150)
def lifts_at_exceptional_prime(nmod,l,e):
    """Residue classes with a root obeying strong Hensel at this modulus."""
    m=l**e
    good=set()
    for a in range(1,m):
        if a%l==0:continue
        s=(a+nmod*pow(a,-1,m))%m
        if (2*a-s)%(l**((e+1)//2))!=0:good.add(s)
    return tuple(sorted(good))


@lru_cache(maxsize=40000)
def simple_class(nmod,l):
    if nmod==0:raise ArithmeticError("expected a unit")
    leg=pow(nmod,(l-1)//2,l)
    fixed=2 if leg==1 else 0
    count=(l-1-fixed)//2
    # Choose one explicit class for a CRT certificate. The count includes all.
    for a in range(1,l):
        s=(a+nmod*pow(a,-1,l))%l
        if (2*a-s)%l:return s,count
    raise ArithmeticError("no simple class")


def side_intervals(n,u,t):
    small=isqrt(4*n)+1
    return ((small,t+(n+t-1)//t-1),(t+n//t+1,u+n//u))


def crt_plan(bound):
    moduli=[128,27]+[p for p in PS if 5<=p<=bound]
    bases=[];M=prod(moduli)
    for m in moduli:
        part=M//m
        bases.append(part*pow(part,-1,m))
    return M,moduli,bases


def local_counts(n,plan,intervals):
    M,mods,bases=plan
    root_class=0;classes=1
    for m,basis in zip(mods,bases):
        if m in (27,128):
            prime,exponent=(2,7) if m==128 else (3,3)
            res=lifts_at_exceptional_prime(n%m,prime,exponent)
            s,c=res[0],len(res)
        else:
            s,c=simple_class(n%m,m)
        root_class+=s*basis
        classes*=c
    root_class%=M
    counts=[];examples=[]
    for lo,hi in intervals:
        assert lo<=hi
        width=hi-lo+1
        counts.append(width//M*classes)
        witness=lo+(root_class-lo)%M
        assert lo<=witness<=hi and witness%2==0
        examples.append(witness)
    return counts,examples


@lru_cache(maxsize=512)
def squares(m):
    return set(a*a%m for a in range(m))


def geometric_cut(n):
    r,u,t,t1,t2=first_cuts(n)
    hi=half_limit(n,t1);h=r+1
    assert hi-h in (-1,0)
    if hi<h:
        return "right","empty half-sum interval",None
    diff=h*h-n
    for m in (64,27,*PS[2:]):
        if diff%m not in squares(m):
            return "right","nonsquare modulo "+str(m),None
    z=isqrt(diff)
    if z*z!=diff:return "right","integer nonsquare",None
    p,q=h+z,h-z
    assert p*q==n and 1<q<p<=u and p<=t1
    return "equal" if p==t1 else "left","square", (p,q)


def main():
    products=read("cohort-public.json")
    control_products=read("results/control-products.json")
    plans=(crt_plan(719),crt_plan(359))
    print("modulus bits",*[p[0].bit_length() for p in plans],flush=True)
    cases={};by_group={}
    for name,raw in products.items():
        n=int(raw);r,u,t,t1,t2=first_cuts(n)
        intervals=side_intervals(n,u,t)
        limits=(t1+n//t1+1,t2+(n+t2-1)//t2-1)
        c,w=local_counts(n,plans[0],intervals)
        c2,w2=local_counts(n,plans[1],(limits,))
        decision,why,hit=geometric_cut(n)
        near=[x for x in (t-1,t,t+1) if n%x==0]
        assert not near
        cases[name]={"first_log":decision,"public_reason":why,"distance1":str(t1-r),
                     "fraction_bits_removed":log2(u-r)-log2(t1-r),
                     "second_half_sum_count":str(half_limit(n,t2)-half_limit(n,t1)),
                     "ordinary_local_lower_log2":[log2(v) for v in c],
                     "ordinary_local_at_least_powers_of_two":[v.bit_length()-1 for v in c],
                     "ordinary_examples":[str(x) for x in w],
                     "geo_second_local_at_least_power_of_two":c2[0].bit_length()-1,
                     "geo_second_example":str(w2[0])}
    for tag in ("holdout","confirm","all"):
        rows=[v for k,v in cases.items() if k.startswith(tag) or tag=="all"]
        reasons=Counter(v["public_reason"] for v in rows)
        by_group[tag]={"number":len(rows),"directions":Counter(v["first_log"] for v in rows),
            "empty_half_sum_intervals":reasons["empty half-sum interval"],
            "reasons":reasons,"first_distance_log2":bits_summary([log2(int(v["distance1"])) for v in rows]),
            "log2_inverse_fraction_of_prime_interval":bits_summary([v["fraction_bits_removed"] for v in rows]),
            "second_half_sum_count_log2":bits_summary([log2(int(v["second_half_sum_count"])) for v in rows]),
            "ordinary_candidate_log2_left":bits_summary([v["ordinary_local_lower_log2"][0] for v in rows]),
            "ordinary_candidate_log2_right":bits_summary([v["ordinary_local_lower_log2"][1] for v in rows]),
            "ordinary_at_least_power_of_two":min(min(v["ordinary_local_at_least_powers_of_two"]) for v in rows),
            "geo_second_at_least_power_of_two":min(v["geo_second_local_at_least_power_of_two"] for v in rows)}
    controls={}
    for key,raw in control_products.items():
        n=int(raw);r,u,t,t1,t2=first_cuts(n)
        d,why,pr=geometric_cut(n)
        candidates=[x for x in (t-1,t,t+1) if n%x==0]
        recovered=(candidates[0],n//candidates[0]) if candidates else pr
        # A right log response may have been decided before looking at the neighboring
        # row. The three explicitly named diagnostic positions use identical rules.
        if recovered is None:
            small=[x for x in (t1-1,t1,t1+1) if n%x==0]
            recovered=(small[0],n//small[0]) if small else None
        assert recovered is not None and recovered[0]*recovered[1]==n
        controls[key]={"log_direction":d,"log_reason":why,
                       "arithmetic_cut":str(t),"geometric_cut":str(t1),
                       "recovered_p":str(recovered[0]),"recovered_q":str(recovered[1]),
                       "arithmetic_three_found":bool(candidates)}
    out={"plans":[{"last_prime":p[1][-1],"number_of_distinct_primes":len(p[1]),
                   "modulus_bits":p[0].bit_length(),"M":str(p[0])} for p in plans],
         "groups":by_group,"arithmetic_three_hits_ordinary_cohort":0,"control_results":controls}
    (ROOT/"results"/"public-geometry.json").write_text(json.dumps(out,indent=2)+"\n")
    (ROOT/"results"/"public-cases.json").write_text(json.dumps(cases,separators=(",",":"))+"\n")
    print(by_group["all"],flush=True)
if __name__=="__main__":main()
