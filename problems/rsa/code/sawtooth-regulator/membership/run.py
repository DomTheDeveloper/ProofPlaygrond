"""Produce the public-only transcripts first, then score the held-back labels."""
import argparse
import csv
import gzip
import hashlib
import json
import math
import statistics
import subprocess
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

from membership import (classify_child, direct_center, eligible, from_interval,
                        legendre)
from prepare import DATA, ROOT, primes_upto

OUT = ROOT / "results"
TWISTS = [p for p in primes_upto(997) if p % 8 == 5]


def save(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2) + "\n")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def choices(n, limit):
    # Keep 2 sqrt(tN) below N, so a coprime center can only be Q=t.
    return [t for t in TWISTS if 4*t < n and eligible(n, t)][:limit]


def small_inputs():
    return [int(x) for x in (DATA / "small_public.txt").read_text().split()]


def public_centers():
    requests = [(n,t) for n in small_inputs() for t in [1]+choices(n,8)]
    data = "".join(f"{n} {t}\n" for n,t in requests)
    start = time.perf_counter()
    reply = subprocess.run([str(ROOT / "batch_centers")], input=data, capture_output=True,
                           text=True, check=True).stdout
    path = OUT / "center_transcripts.tsv.gz"
    with gzip.open(path, "wt") as out:
        out.write("N\tt\tcenter_P\tcenter_Q\tsign\troot\tsteps\n")
        for (n,t), line in zip(requests, reply.splitlines(), strict=True):
            fields = list(map(int, line.split()))
            assert fields[:2] == [n,t]
            out.write("\t".join(map(str, fields))+"\n")
    save("center_freeze.json",dict(sha256=digest(path), rows=len(requests),
                                   elapsed_seconds=time.perf_counter()-start))


def analytic():
    from fast_eval import enclose
    public = small_inputs()
    jobs = [(n,t) for n in public[:48] for t in [1]+choices(n,3)]
    jobs += [(n,t) for n in (91,119,667,1111,215291560049347)
             for t in ([1] if n>10**12 else [1]+choices(n,3))]
    rows = []
    for n,t in jobs:
        start = time.perf_counter()
        a = enclose(4*n*t, 0, max_terms=70000000)
        scale = 1 << a["scale"]
        lower, upper = Fraction(a["lo"],scale), Fraction(a["hi"],scale)
        assert upper - lower < 1
        middle_start = time.perf_counter()
        result = from_interval(n,t,lower,upper)
        if result["outcome"] == "inconclusive":
            raise ArithmeticError("no verifiable midpoint result")
        rows.append(dict(N=n,t=t,T_lower=str(lower),T_upper=str(upper),
                         width=float(upper-lower),character_cutoff=a["M"],
                         special_function_calls=a["kernel_calls"],
                         elapsed_analytic_seconds=middle_start-start,
                         elapsed_navigation_seconds=time.perf_counter()-middle_start,
                         **result))
    save("analytic_transcripts.json", rows)
    save("analytic_freeze.json",dict(sha256=digest(OUT/"analytic_transcripts.json"),
                                     rows=len(rows)))
    archived=[]
    for row in json.loads((DATA/"archived_T.json").read_text()):
        start=time.perf_counter()
        answer=from_interval(row["n"],1,row["lower"],row["upper"])
        archived.append(dict(N=row["n"],bits=row["n"].bit_length(),**answer,
                             elapsed_navigation_seconds=time.perf_counter()-start))
    save("archived_scalar_only.json",archived)


def fold():
    for group in ("fresh","holdout"):
        inputs=(DATA/(group+".hex")).read_text()
        start=time.perf_counter()
        result=subprocess.run([str(ROOT/"fold")],input=inputs,text=True,
                              capture_output=True,check=True).stdout
        assert len(result.splitlines())==len(inputs.splitlines())
        path=OUT/(group+"_fold.tsv.gz")
        with gzip.open(path,"wt") as target:
            target.write("cut_hex\tfold2_bit\tfold4_bit\tproper_gcd_hex\n")
            for line in result.splitlines():
                target.write("\t".join(line.split())+"\n")
        save(group+"_fold_freeze.json",dict(sha256=digest(path),cases=len(result.splitlines()),
                                            seconds=time.perf_counter()-start))


def check_pascal():
    stats=Counter()
    for q in primes_upto(251):
        if q==2: continue
        for p in primes_upto(251):
            if not q<p<2*q: continue
            n=p*q
            choose=1
            for k in range(2*q):
                expected=1 if k<q else n+1-p if k<p else n+1-p-q
                actual=((-1 if k%2 else 1)*choose)%n
                assert actual==expected and (actual%2)==int(k<p)
                if k%2: assert choose%2==0
                stats["coefficients"]+=1
                choose=choose*(n-1-k)//(k+1)
            stats["products"]+=1
    # Independently enumerate every coefficient for a small modulus and fold it.
    for n in (15,35,51,77,91,119,143,187):
        totals=[0]*4
        a=1
        for k in range(n):
            totals[k%4]=(totals[k%4]+(-1)**k*a)%n
            a=a*(n-1-k)//(k+1)
        M=n-1
        for r in range(4):
            cosine=(1,0,-1,0)[(M//2+r)%4]
            closed=(((-1)**r*pow(2,M,n)+2*pow(2,M//2,n)*cosine)*pow(4,-1,n))%n
            assert totals[r]==closed
    save("pascal_identity.json",dict(stats))


def score():
    labels={int(v["N"]):(int(v["P"]),int(v["q"]))
            for v in csv.DictReader((DATA/"small_labels.tsv").open(),delimiter="\t")}
    first_hit=Counter()
    no_base=[]
    groups=defaultdict(list)
    statuses=Counter()
    child_stats=Counter()
    example=None
    with gzip.open(OUT/"center_transcripts.tsv.gz","rt") as f:
        assert digest(OUT/"center_transcripts.tsv.gz")==json.loads((OUT/"center_freeze.json").read_text())["sha256"]
        for item in csv.DictReader(f,delimiter="\t"):
            n,t,p0,q0,sign,root,steps=(int(item[s]) for s in
                ("N","t","center_P","center_Q","sign","root","steps"))
            P,q=labels[n]
            assert P*q==n and 2*p0%q0==0 and (2*t*n)%q0==0
            assert (root*root-sign*q0)%n==0
            factor=math.gcd(q0,n)
            if t==1:
                if factor==1:
                    assert q0==2
                    no_base.append(n)
                continue
            groups[n].append(factor>1)
            u,v=legendre(P,t),legendre(q,t)
            assert u==v and u in (-1,1)
            if factor>1:
                assert factor in (P,q)
            else:
                assert q0==t and sign==1 and u==v==1 and pow(root,2,n)==t
            statuses[("minus" if u==-1 else "plus")+("_split" if factor>1 else "_root")]+=1
            if factor==1:
                cert={"outcome":"square_root","root":root}
                # The balanced-size row chart has ceil(sqrt N) <= P <= 2^b-1.
                # Only use this test on same-width factors.
                if P.bit_length()!=q.bit_length():continue
                lo,hi=math.isqrt(n)+1,(1<<q.bit_length())-1;depth=0
                decided=classify_child(n,lo,(lo+hi)//2,cert,t)
                child_stats["root_children"]+=1
                child_stats["root_children_out"]+=decided=="out"
                while lo<hi:
                    mid=(lo+hi)//2
                    for side,a,b in (("L",lo,mid),("R",mid+1,hi)):
                        status=classify_child(n,a,b,cert,t)
                        assert status!="in" and (status!="out" or not a<=P<=b)
                        child_stats["path_children"]+=1
                        if status=="out":
                            child_stats["path_children_out"]+=1
                            if example is None and b-a>=3:
                                example=dict(N=n,t=t,root=root,depth=depth,child=side,
                                             lower=a,upper=b,parent=[lo,hi],larger_prime=P)
                    if P<=mid:hi=mid
                    else:lo=mid+1
                    depth+=1
    for vals in groups.values():
        first_hit[next((i for i,v in enumerate(vals,1) if v),0)]+=1
    folds={}
    for group in ("fresh","holdout"):
        path=OUT/(group+"_fold.tsv.gz")
        assert digest(path)==json.loads((OUT/(group+"_fold_freeze.json")).read_text())["sha256"]
        ns=[int(x,16) for x in (DATA/(group+".hex")).read_text().splitlines()]
        qs=[int(x,16) for x in (DATA/(group+"_labels.hex")).read_text().splitlines()]
        counts=Counter()
        with gzip.open(path,"rt") as f:
            for n,q,v in zip(ns,qs,csv.DictReader(f,delimiter="\t"),strict=True):
                p=n//q
                assert n==p*q and q<p<2*q and n.bit_length()==2048
                k=int(v["cut_hex"],16); bit=int(k<p)
                assert k%2 and math.isqrt(n)<=k<2*q
                counts["cases"]+=1;counts["right"]+=bit
                for col in ("fold2_bit","fold4_bit"):
                    counts[col+"_correct"]+=int(v[col])==bit
                counts["proper_gcds"]+=v["proper_gcd_hex"]!="0"
        folds[group]=dict(counts)
    analytic=json.loads((OUT/"analytic_transcripts.json").read_text())
    assert digest(OUT/"analytic_transcripts.json")==json.loads((OUT/"analytic_freeze.json").read_text())["sha256"]
    for a in analytic:
        n,t=a["N"],a["t"]
        if n<10**9:
            cf=direct_center(n,t)
            assert cf["Q"]==a["center_Q"]
        if a["outcome"]=="square_root": assert pow(a["root"],2,n)==t
        if a["outcome"]=="factor": assert 1<a["divisor"]<n and n%a["divisor"]==0
    archived=json.loads((OUT/"archived_scalar_only.json").read_text())
    summary=dict(small_products=len(labels),twists=len(groups),center_checks=sum(statuses.values()),
                 conditioned_center_outcomes=dict(statuses),first_split_histogram=dict(sorted(first_hit.items())),
                 unproductive_untwisted=len(no_base),
                 unproductive_untwisted_then_split=sum(any(groups[n]) for n in no_base),
                 filter_tests=dict(child_stats),filter_example=example,
                 fresh_analytic_cases=len(analytic),fresh_analytic_twists=sum(a["t"]!=1 for a in analytic),
                 fresh_analytic_outcomes=dict(Counter(a["outcome"] for a in analytic)),
                 fresh_analytic_twist_outcomes=dict(Counter(a["outcome"] for a in analytic if a["t"]!=1)),
                 median_fresh_navigation_ms=statistics.median(a["elapsed_navigation_seconds"] for a in analytic)*1000,
                 archived_scalar_only_outcomes=dict(Counter(a["outcome"] for a in archived)),
                 archived_scalar_only=len(archived),folds=folds)
    save("summary.json",summary)
    print(json.dumps(summary,indent=2))


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("job",choices=["centers","analytic","fold","pascal","score"])
    job=parser.parse_args().job
    {"centers":public_centers,"analytic":analytic,"fold":fold,
     "pascal":check_pascal,"score":score}[job]()
