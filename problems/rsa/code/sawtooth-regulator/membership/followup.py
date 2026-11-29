"""Continue finite sweeps, replay failed untwisted centers, and separate labeled diagnostics."""
import argparse
import csv
import gzip
import json
import math
import statistics
import time
from dataclasses import asdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from all_classes import forces
from membership import direct_center, from_interval
from prepare import DATA, ROOT, primes_upto
from run import choices

OUT=ROOT/"results"


def save(name,obj):
    (OUT/name).write_text(json.dumps(obj,indent=2)+"\n")


def menu(limit):
    primes=primes_upto(limit)[1:]
    results=[(1,())]+[(p,(p,)) for p in primes]
    for i,p in enumerate(primes):
        if p*p>limit:break
        for q in primes[i+1:]:
            if p*q>limit:break
            results.append((p*q,(p,q)))
    return sorted(results)


def missing_small():
    available=set()
    with gzip.open(OUT/"all_centers.tsv.gz","rt") as f:
        for row in csv.DictReader(f,delimiter="\t"):
            n=int(row["N"])
            if 1<math.gcd(n,int(row["center_Q"]))<n:
                available.add(n)
    missing=[int(x) for x in (DATA/"all_public.txt").read_text().split() if int(x) not in available]
    possible=menu(997)
    trials=[]
    from fast_eval import enclose
    for n in missing:
        case=[]
        for m,aux in possible:
            if m<=61 or m*n%4!=3:continue
            val=math.gcd(n,m)
            if 1<val<n:
                case.append(dict(m=m,outcome="multiplier_gcd",divisor=val))
                break
            enc=enclose(4*n*m,0)
            lower=Fraction(enc["lo"],1<<enc["scale"]); upper=Fraction(enc["hi"],1<<enc["scale"])
            ans=from_interval(n,m,lower,upper)
            case.append(dict(m=m,lower=str(lower),upper=str(upper),**ans))
            if "divisor" in ans:
                assert n%ans["divisor"]==0
                break
        trials.append(dict(N=n,trials=case))
    save("extended_small.json",trials)
    print("Extended small",len(missing),[(r["trials"][-1]["m"],r["trials"][-1]["outcome"]) for r in trials])


def extended_wide():
    max_m=4093
    candidates=menu(max_m)
    output=[]
    for group in ("fresh","holdout"):
        inputs=[int(x,16) for x in (DATA/(group+".hex")).read_text().split()]
        qs=[int(x,16) for x in (DATA/(group+"_labels.hex")).read_text().split()]
        path=OUT/(group+"_retrospective_twists.tsv.gz")
        with gzip.open(path,"rt") as f:
            missed=[int(s["index"]) for s in csv.DictReader(f,delimiter="\t")
                    if int(s["first_forced_multiplier"])==0]
        for idx in missed:
            n,q=inputs[idx],qs[idx];p=n//q
            pos=0;hit=None
            for m,aux in candidates:
                if n*m%4!=3 or math.gcd(n,m)!=1:continue
                pos+=1
                if m>199 and forces(p,q,aux):
                    hit=dict(m=m,position=pos);break
            output.append(dict(cohort=group,index=idx,first_forced=hit))
    save("extended_wide_retrospective.json",output)
    print("Extended wide",len(output),sum(r["first_forced"] is not None for r in output),
          max(r["first_forced"]["m"] for r in output if r["first_forced"]))


def units():
    from relations import search,verify_unit
    archive=json.loads((OUT/"archived_scalar_only.json").read_text())
    results=[]
    for case in archive:
        if case["outcome"]!="untwisted_center_2":continue
        n=case["N"];trials=[]
        for t in choices(n,5):
            start=time.perf_counter()
            cert,stats=search(n*t,11000,1300000,single_large=True)
            row=dict(t=t,seconds=time.perf_counter()-start,stats=asdict(stats))
            if cert is None:
                trials.append(dict(row,outcome="no_unit_found"));continue
            verify_unit(n*t,cert.coefficients,11000)
            lo,hi=Fraction(cert.interval.lower),Fraction(cert.interval.upper)
            assert lo>0 and hi-lo<=1
            ans=from_interval(n,t,lo,hi)
            row.update(lower=str(lo),upper=str(hi),coefficients=sorted(cert.coefficients.items()),**ans)
            trials.append(row)
            if "divisor" in ans:
                assert 1<ans["divisor"]<n and n%ans["divisor"]==0
                break
        results.append(dict(N=n,trials=trials))
        save("untwisted_80_followup.json",results)
        print(n,[(x["t"],x["outcome"]) for x in trials],flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("job",choices=("small","wide","units"))
    job=parser.parse_args().job
    {"small":missing_small,"wide":extended_wide,"units":units}[job]()
