"""Test local obstructions for all ten possible pairs of odd prime classes mod 8."""
import argparse
import csv
import gzip
import hashlib
import json
import random
import subprocess
import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod
from pathlib import Path

from local_obstructions import possibilities, search
from membership import direct_center, from_interval, legendre
from prepare import DATA, ROOT, primes_upto

OUT=ROOT/"results"
SMALL_PRIMES=primes_upto(199)
MULTIPLIERS = sorted([(1, ())] + [(p,(p,)) for p in SMALL_PRIMES if p>2]
                     + [(p*q,(p,q)) for p,q in combinations(SMALL_PRIMES[1:],2) if p*q<=199])


def save(name,data):
    (OUT/name).write_text(json.dumps(data,indent=2)+"\n")


def checksum(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def public_list(n, ceiling):
    return [(m, factors) for m,factors in MULTIPLIERS
            if m<=ceiling and n*m%4==3 and gcd(n,m)==1]


@lru_cache(maxsize=4096)
def small_qr(a, ell):
    return legendre(a % ell, ell)


def auxiliary_symbol(a, p):
    sign=-1 if a%4==p%4==3 else 1
    return sign*small_qr(p%a,a)


@lru_cache(maxsize=4096)
def forced_from_bits(rp,rq,extras,signs):
    values=dict(zip(("p","q","s","t"),(rp,rq)+extras))
    names=list(values)[2:]
    edges=[(a,v) for a in names for v in ("p","q")]
    if len(names)==2: edges.append(("s","t"))
    return not possibilities(values,dict(zip(edges,signs)))


def forces(p, q, factors):
    signs=tuple(auxiliary_symbol(a,v) for a in factors for v in (p,q))
    if len(factors)==2:
        signs+=(small_qr(factors[0]%factors[1],factors[1]),)
    return forced_from_bits(p%8,q%8,tuple(a%8 for a in factors),signs)


def generate():
    labels=[p for p in primes_upto(997) if p>=101]
    pairs=list(combinations(labels,2))
    random.Random(214896).shuffle(pairs)
    (DATA/"all_public.txt").write_text("".join(f"{p*q}\n" for q,p in pairs))
    (DATA/"all_labels.tsv").write_text("N\tP\tq\n"+"".join(f"{p*q}\t{p}\t{q}\n" for q,p in pairs))


def centers():
    raw=[int(x) for x in (DATA/"all_public.txt").read_text().split()]
    requests=[(n,m) for n in raw for m,_ in public_list(n,61)]
    start=time.perf_counter()
    response=subprocess.run([str(ROOT/"batch_centers")],
        input="".join(f"{n} {m}\n" for n,m in requests),
        capture_output=True,text=True,check=True).stdout
    path=OUT/"all_centers.tsv.gz"
    with gzip.open(path,"wt") as out:
        out.write("N\tm\tcenter_Q\n")
        for pair,line in zip(requests,response.splitlines(),strict=True):
            n,m,p0,Q,sign,w,steps=map(int,line.split())
            assert pair==(n,m) and (w*w-sign*Q)%n==0
            out.write(f"{n}\t{m}\t{Q}\n")
    save("all_centers_freeze.json",dict(cases=len(raw),centers=len(requests),sha256=checksum(path),
                                       seconds=time.perf_counter()-start))


def analytic():
    from fast_eval import enclose
    raw=[int(x) for x in (DATA/"all_public.txt").read_text().split()][:128]
    results=[]
    for n in raw:
        trials=[]
        for m,_ in public_list(n,61):
            start=time.perf_counter()
            a=enclose(4*n*m,0)
            denom=1<<a["scale"]
            lo,hi=Fraction(a["lo"],denom),Fraction(a["hi"],denom)
            navigation=time.perf_counter()
            result=from_interval(n,m,lo,hi)
            trials.append(dict(m=m,lower=str(lo),upper=str(hi),cutoff=a["M"],
                               analytic_seconds=navigation-start,
                               navigation_seconds=time.perf_counter()-navigation,**result))
            if "divisor" in result:
                assert 1<result["divisor"]<n and n%result["divisor"]==0
                break
        results.append(dict(N=n,trials=trials))
    save("all_analytic.json",results)
    save("all_analytic_freeze.json",dict(sha256=checksum(OUT/"all_analytic.json"),cases=len(raw)))


def representative(template, rp, rq):
    ps=primes_upto(1200)[1:]
    p=next(x for x in ps if x%8==rp)
    q=next(x for x in ps if x%8==rq and x!=p)
    assignment=template["symbols"]
    found=[]
    names=("s","t")[:len(template["aux_mod8"])]
    for name,mod8 in zip(names,template["aux_mod8"]):
        def valid(x):
            if x%8!=mod8 or x in [p,q]+found: return False
            if legendre(x,p)!=assignment[name+"/p"] or legendre(x,q)!=assignment[name+"/q"]:return False
            return name!="t" or legendre(found[0],x)==assignment["s/t"]
        found.append(next(x for x in ps if valid(x)))
    return p,q,found


def templates():
    output=[]
    for group,records in search().items():
        rp,rq=map(int,group.split(","))
        selection=next(w for w in records if w["number_of_working_templates"])
        template=selection["first_template"]
        p,q,aux=representative(template,rp,rq)
        d=p*q*prod(aux)
        witnesses=[]
        for size in range(1,len(aux)+2):
            for terms in combinations([2]+aux,size):
                C=prod(terms)
                for signed in [C,-C]:
                    moduli=[8]+[ell*ell if C%ell==0 else ell for ell in [p,q]+aux]
                    obstruction=None
                    for M in moduli:
                        squares={a*a%M for a in range(M)}
                        if all((signed+d*y2)%M not in squares for y2 in squares):
                            obstruction=M
                            break
                    assert obstruction is not None
                    witnesses.append(dict(norm=signed,obstructing_modulus=obstruction))
        # A second period computation verifies splitting on the numerical representatives.
        midpoint=direct_center(p*q,prod(aux))
        assert 1<gcd(midpoint["Q"],p*q)<p*q
        output.append(dict(residue_classes=[rp,rq],template=template,representative=[p,q],
                           auxiliaries=aux,obstructions=witnesses,midpoint=midpoint))
    save("template_witnesses.json",output)


def score():
    labels={int(v["N"]):(int(v["P"]),int(v["q"]))
            for v in csv.DictReader((DATA/"all_labels.tsv").open(),delimiter="\t")}
    center=OUT/"all_centers.tsv.gz"
    assert checksum(center)==json.loads((OUT/"all_centers_freeze.json").read_text())["sha256"]
    forced=seen=violations=0;first={};proved_first={}
    with gzip.open(center,"rt") as f:
        for v in csv.DictReader(f,delimiter="\t"):
            n,m,Q=map(int,(v["N"],v["m"],v["center_Q"]))
            p,q=labels[n]
            factors=dict(MULTIPLIERS)[m]
            hit=1<gcd(Q,n)<n
            if hit: first.setdefault(n,m)
            guarantee=forces(p,q,factors)
            if guarantee: proved_first.setdefault(n,m)
            seen+=1;forced+=guarantee;violations+=int(guarantee and not hit)
    assert violations==0
    def gate(n,p,q):
        for j,(m,aux) in enumerate(public_list(n,199),1):
            if forces(p,q,aux): return m,j
        return 0,0
    wide={}
    for group in ("fresh","holdout"):
        ns=[int(line,16) for line in (DATA/(group+".hex")).read_text().split()]
        qs=[int(line,16) for line in (DATA/(group+"_labels.hex")).read_text().split()]
        output=OUT/(group+"_retrospective_twists.tsv.gz")
        hist=Counter();positions=[]
        with gzip.open(output,"wt") as f:
            f.write("index\tfirst_forced_multiplier\tpublic_list_position\n")
            for i,(n,q) in enumerate(zip(ns,qs,strict=True)):
                p=n//q
                assert p*q==n and n.bit_length()==2048
                m,j=gate(n,p,q)
                if j:positions.append(j)
                hist[m]+=1
                f.write(f"{i}\t{m}\t{j}\n")
        wide[group]=dict(cases=len(ns),forced_under_199=len(positions),
                         max_public_list_position=max(positions),
                         median_public_list_position=__import__("statistics").median(positions),
                         hist=dict(sorted(hist.items())))
    path=OUT/"all_analytic.json"
    assert checksum(path)==json.loads((OUT/"all_analytic_freeze.json").read_text())["sha256"]
    measured=json.loads(path.read_text());hits=Counter();attempts=0
    for row in measured:
        n=row["N"];p,q=labels[n]
        attempts+=len(row["trials"])
        for trial in row["trials"]:
            c=direct_center(n,trial["m"])
            assert c["Q"]==trial["center_Q"]
        last=row["trials"][-1]
        if "divisor" in last:
            assert last["divisor"] in (p,q)
            hits[",".join(map(str,sorted((p%8,q%8))))]+=1
    summary=dict(small_semiprimes=len(labels),actual_centers=seen,successful_public_sweep=len(first),
                 largest_first_successful_multiplier=max(first.values()),
                 condition_forces_split=forced,counterexamples_to_condition=violations,
                 small_with_forced_choice_under_61=len(proved_first),
                 analytic_n_only_cases=len(measured),analytic_n_only_splits=sum(hits.values()),
                 analytic_evaluations=attempts,analytic_split_by_input_classes=dict(sorted(hits.items())),
                 retrospective_2048=wide)
    save("all_summary.json",summary)
    print({k:v for k,v in summary.items() if k!="retrospective_2048"})
    print({k:(v["forced_under_199"],v["max_public_list_position"]) for k,v in wide.items()})


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("job",choices=("generate","centers","analytic","templates","score"))
    job=parser.parse_args().job
    {"generate":generate,"centers":centers,"analytic":analytic,"templates":templates,"score":score}[job]()
