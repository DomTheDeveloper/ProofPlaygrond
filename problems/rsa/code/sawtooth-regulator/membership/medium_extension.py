"""Apply a larger published budget only to the failures of the first medium run."""
from fractions import Fraction
from dataclasses import asdict
from pathlib import Path
import json
import time

from all_classes import public_list
from membership import from_interval
from prepare import ROOT
from relations import search, verify_unit

out=ROOT/"results"
cases=json.loads((out/"relations_medium.json").read_text())
extended=[]
for case in cases:
    if "divisor" in case["trials"][-1]:
        continue
    n=case["N"]
    previous={r["m"]:r for r in case["trials"]}
    # Skip a midpoint already reached with an unproductive norm. Larger budgets
    # can help a previous relation search that returned no multiple at all.
    choices=[m for m,_ in public_list(n,149)
             if m not in previous or previous[m]["outcome"]=="no_unit_found"][:6]
    trials=[]
    for m in choices:
        start=time.perf_counter()
        cert,stats=search(n*m,24000,4000000,single_large=True)
        row=dict(m=m,bound=24000,span=4000000,stats=asdict(stats),
                 relation_seconds=time.perf_counter()-start)
        if cert is None:
            trials.append(dict(row,outcome="no_unit_found"))
            continue
        verify_unit(n*m,cert.coefficients,24000)
        lo,hi=Fraction(cert.interval.lower),Fraction(cert.interval.upper)
        answer=from_interval(n,m,lo,hi)
        trials.append(dict(row,coefficients=sorted(cert.coefficients.items()),
                           lower=str(lo),upper=str(hi),**answer))
        if "divisor" in answer:
            assert n%answer["divisor"]==0 and 1<answer["divisor"]<n
            break
    extended.append(dict(N=n,trials=trials))
    (out/"medium_extension.json").write_text(json.dumps(extended,indent=2)+"\n")
    print(n.bit_length(),[(r["m"],r["outcome"]) for r in trials],flush=True)
