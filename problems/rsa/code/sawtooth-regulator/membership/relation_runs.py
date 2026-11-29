"""Fresh labeled-at-generation inputs, a public-only solver, and bounded full-width runs."""
import argparse
import json
import random
import time
from dataclasses import asdict
from fractions import Fraction
from pathlib import Path
from sympy import isprime

from all_classes import public_list
from membership import from_interval
from prepare import DATA, ROOT
from relations import search, verify_unit
from run import digest

OUT = ROOT / "results"


def generate():
    rng = random.Random(606583411)
    rows, used = [], set()
    for bits, count in ((80, 12), (96, 4)):
        def prime():
            while True:
                v = rng.getrandbits(bits // 2) | (1 << (bits // 2 - 1)) | 1
                if v not in used and isprime(v):
                    return v
        while sum(r[0] == bits for r in rows) < count:
            a, b = prime(), prime()
            if a != b and (a*b).bit_length() == bits:
                used.update((a, b))
                rows.append((bits, a*b, max(a,b), min(a,b)))
    (DATA / "medium_public.txt").write_text("".join(f"{r[1]}\n" for r in rows))
    (DATA / "medium_labels.tsv").write_text("N\tP\tq\n"+"".join(f"{n}\t{p}\t{q}\n" for _,n,p,q in rows))


def solve(mode):
    wide = mode == "wide"
    if wide:
        ns = [int(x,16) for x in (DATA / "fresh.hex").read_text().splitlines()[:16]]
    else:
        ns = list(map(int,(DATA / "medium_public.txt").read_text().split()))
    rows = []
    path = OUT / ("relations_" + mode + ".json")
    for case, n in enumerate(ns):
        bits = n.bit_length()
        bound, span = ((6500,100000) if wide else
                       (11000,1300000) if bits == 80 else (18000,2000000))
        limit = 2 if wide else 4
        trials = []
        for m,_ in public_list(n,61)[:limit]:
            started = time.perf_counter()
            certificate, stats = search(n*m,bound,span,single_large=True)
            item = dict(m=m, bound=bound, span=span, stats=asdict(stats),
                        relation_seconds=time.perf_counter()-started)
            if certificate is None:
                trials.append(dict(item,outcome="no_unit_found"))
                continue
            verify_unit(n*m,certificate.coefficients,bound)
            lo,hi = Fraction(certificate.interval.lower),Fraction(certificate.interval.upper)
            started=time.perf_counter()
            answer=from_interval(n,m,lo,hi)
            trials.append(dict(item,lower=str(lo),upper=str(hi),
                               coefficients=sorted(certificate.coefficients.items()),
                               navigation_seconds=time.perf_counter()-started,**answer))
            if "divisor" in answer:
                assert 1<answer["divisor"]<n and n%answer["divisor"]==0
                break
        rows.append(dict(index=case,N=n,trials=trials))
        path.write_text(json.dumps(rows,indent=2)+"\n")
        print(mode,case,bits,[(v["m"],v["outcome"]) for v in trials],flush=True)
    (OUT/("relations_"+mode+"_freeze.json")).write_text(json.dumps(dict(sha256=digest(path),cases=len(rows)))+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=("generate","medium","wide"))
    mode=parser.parse_args().mode
    if mode=="generate":generate()
    else:solve(mode)
