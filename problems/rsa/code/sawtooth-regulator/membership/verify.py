"""Replay stored certificates and cross-check results from the producer scripts."""
import csv
import gzip
import hashlib
import json
from collections import Counter
from fractions import Fraction

from all_classes import auxiliary_symbol, possibilities, templates
from decide import decide
from membership import direct_center, from_interval, legendre
from prepare import DATA, ROOT
from relations import verify_unit
from unit_relation import interval_for_relation
from sympy import isprime

OUT=ROOT/"results"


def read(name):
    return json.loads((OUT/name).read_text())


def check_navigation(n, m, trial):
    if "divisor" in trial:
        g=trial["divisor"]
        assert 1<g<n and n%g==0
    if trial["outcome"]=="square_root":
        assert pow(trial["root"],2,n)==m%n
    if "lower" not in trial:return
    lo,hi=Fraction(trial["lower"]),Fraction(trial["upper"])
    assert lo>0 and hi-lo<=1
    cert=from_interval(n,m,lo,hi)
    assert cert["outcome"]==trial["outcome"]
    for key in ("center_Q","divisor","root"):
        if key in trial: assert cert[key]==trial[key]

def check_relation(n, row, bound):
    if "coefficients" not in row: return
    coeff=dict(row["coefficients"])
    verify_unit(n*row.get("m",row.get("t")),coeff,bound)
    # Sorting certificate terms can change the last outward-rounded decimal.
    # A tighter independent evaluation must be contained in both saved endpoints.
    computed=interval_for_relation(n*row.get("m",row.get("t")), coeff, extra_digits=36)
    assert Fraction(row["lower"]) <= Fraction(computed.lower)
    assert Fraction(computed.upper) <= Fraction(row["upper"])


def main():
    # Replay every analytic-only small sample with scalar endpoints, without factor labels.
    for row in read("analytic_transcripts.json"):
        n,m=row["N"],row["t"]
        trial=dict(row,lower=row["T_lower"],upper=row["T_upper"])
        check_navigation(n,m,trial)
    for row in read("all_analytic.json")+read("extended_small.json"):
        for trial in row["trials"]:
            check_navigation(row["N"],trial["m"],trial)
    for row in read("branch_examples.json"):
        assert pow(row["root"],2,row["N"])==row["t"]
        args=dict(n=row["N"],lower=row["parent"][0],upper=row["parent"][1],cut=row["mid"],
                  multipliers=[row["t"]],max_terms=100000)
        observed=decide(**args)
        assert observed["direction"]==("right" if row["classified"][0]=="out" else "left")
    # For the hard two-auxiliary template, explicitly verify both mutual quadratic symbols.
    for mutual in (-1,1):
        classes=dict(p=1,q=1,s=3,t=5)
        signs={("s","p"):1,("s","q"):-1,("t","p"):-1,("t","q"):1,("s","t"):mutual}
        assert not possibilities(classes,signs)
    templates()
    assert len(read("template_witnesses.json"))==10
    for row in read("untwisted_80_followup.json"):
        for trial in row["trials"]:
            check_relation(row["N"],trial,11000)
            check_navigation(row["N"],trial["t"],trial)
    medium_labels={int(v["N"]):(int(v["P"]),int(v["q"]))
                   for v in csv.DictReader((DATA/"medium_labels.tsv").open(),delimiter="\t")}
    totals={}
    for group in ("medium","wide"):
        path=OUT/("relations_"+group+".json")
        frozen=read("relations_"+group+"_freeze.json")
        assert hashlib.sha256(path.read_bytes()).hexdigest()==frozen["sha256"]
        bins=Counter(); cases=Counter(); positions=0;twists=0
        for row in json.loads(path.read_text()):
            n=row["N"];bits=n.bit_length();cases[bits]+=1
            if group=="medium":
                p,q=medium_labels[n]
                assert p*q==n and isprime(p) and isprime(q)
            for trial in row["trials"]:
                positions+=trial["stats"]["tested"];twists+=1
                check_relation(n,trial,trial["bound"])
                check_navigation(n,trial["m"],trial)
            if "divisor" in row["trials"][-1]:bins[bits]+=1
        totals[group]=dict(cases=dict(cases),split=dict(bins),twists=twists,norm_candidates=positions)
    extension=read("medium_extension.json")
    assert len(extension) == 3
    extension_hits=Counter()
    for row in extension:
        for trial in row["trials"]:
            check_relation(row["N"],trial,trial["bound"])
            check_navigation(row["N"],trial["m"],trial)
        if "divisor" in row["trials"][-1]:
            extension_hits[row["N"].bit_length()]+=1
    totals["medium_extension"]={"additional_splits":dict(extension_hits),"retried":len(extension)}
    summary=read("summary.json"); general=read("all_summary.json")
    assert summary["center_checks"]==40848 and general["actual_centers"]==131930
    new=read("extended_wide_retrospective.json")
    assert len(new)==19 and all(r["first_forced"] for r in new)
    assert max(r["first_forced"]["m"] for r in new)==671
    products=set();primes=set()
    for group in ("fresh","holdout"):
        ns=[int(x,16) for x in (DATA/(group+".hex")).read_text().split()]
        qs=[int(x,16) for x in (DATA/(group+"_labels.hex")).read_text().split()]
        for n,q in zip(ns,qs,strict=True):
            p=n//q
            assert p*q==n and p.bit_length()==q.bit_length()==1024 and n.bit_length()==2048
            assert n not in products and p not in primes and q not in primes
            products.add(n);primes.update((p,q))
    assert len(products)==8192
    out=dict(replayed_product_only_analytic_cases=len(read("all_analytic.json")),
             independent_templates=10,disjoint_wide_products=len(products),distinct_wide_prime_labels=len(primes),
             medium_and_wide=totals,three_archived_80_factors_replayed=True)
    (OUT/"verification.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out,indent=2))

if __name__=="__main__":main()
