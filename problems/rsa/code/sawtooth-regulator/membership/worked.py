"""Recompute the selected interval examples and one full-width analytic plan."""
import json
from fractions import Fraction
from all_classes import public_list
from membership import classify_child, from_interval
from prepare import DATA, ROOT
from fast_eval import enclose, plan

results = ROOT / "results"
records = []
for n, t, low, high in [(249919,37,500,511),(51959,37,228,241)]:
    a = enclose(4*n*t,0)
    scale = 1 << a["scale"]
    lo,hi = Fraction(a["lo"],scale),Fraction(a["hi"],scale)
    answer = from_interval(n,t,lo,hi)
    cut = (low+high)//2
    decisions = [classify_child(n,left,right,answer,t) for left,right in ((low,cut),(cut+1,high))]
    records.append(dict(N=n,t=t,parent=[low,high],mid=cut,classified=decisions,
                        lower=str(lo),upper=str(hi),cutoff=a["M"],**answer))
(results/"branch_examples.json").write_text(json.dumps(records,indent=2)+"\n")
n = int((DATA/"fresh.hex").read_text().splitlines()[0],16)
cutoffs=[]
for m,_ in public_list(n,199)[:4]:
    endpoint,degree,_ = plan(4*n*m,0)
    cutoffs.append(dict(m=m,indices=str(endpoint),digits=len(str(endpoint)),degree=degree))
(results/"wide_cutoff.json").write_text(json.dumps(dict(N_hex=format(n,'x'),cutoffs=cutoffs),indent=2)+"\n")
