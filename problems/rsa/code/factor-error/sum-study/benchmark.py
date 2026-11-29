"""Reproducible blinded benchmarks. Scoring labels are opened after each decision."""
from math import log2
from pathlib import Path
from statistics import median
from time import perf_counter
import argparse
import csv
import json

from sum_search import balanced_domain, exclude, midpoint_direction, plan_window

here=Path(__file__).resolve().parent


def run(bits: int, cohort: str, budget: int, sieve: bool):
    if cohort=='fresh':
        path=here/'data'/f'fresh-{bits}.txt'
    else:
        path=here.parent/'interval-study'/'data'/f'products-{bits}.txt'
    rows=[]
    for line in path.read_text().splitlines():
        n_hex,label=line.split()
        n=int(n_hex,16)
        t0=perf_counter()
        if bits>160:
            start,stop,split=balanced_domain(n,bits//2)
            plan=plan_window(n,stop-start,budget,sieve=sieve)
            empty=exclude(n,start,stop-start,plan)
            sign=False if empty.disjoint and empty.stop>=split else None
            found=None
            work=empty.baby_entries+empty.giant_lookups
            hits=int(not empty.disjoint)
        else:
            sign,res,plan=midpoint_direction(n,bits//2,budget=budget,sieve=sieve)
            work=res.baby_entries+res.giant_lookups
            found=res.p
            hits=res.fingerprint_candidates
        elapsed=perf_counter()-t0
        p=int(label,16)
        actual=(p**4 << bits)>n**3
        assert sign is None or sign==actual
        assert found is None or (found==p and n%found==0)
        assert work<=budget
        rows.append([n_hex,sign,actual,found,work,plan.cost,plan.width,hits,elapsed])
    tag=f'{cohort}-{bits}-'+('crt' if sieve else 'plain')+f'-{budget}'
    with (here/'data'/f'{tag}.csv').open('w',newline='') as fp:
        w=csv.writer(fp)
        w.writerow(['N_hex','above','true_above','recovered_p','list_entries_used','list_entry_budget_planned',
                    'max_window_width','hit_candidates','seconds'])
        w.writerows(rows)
    out={'bits':bits,'cohort':cohort,'sieved':sieve,'budget':budget,'count':len(rows),
         'exact':sum(r[3] is not None for r in rows),'certified_direction':sum(r[1] is not None for r in rows),
         'certified_by_exclusion':sum(r[1] is not None and r[3] is None for r in rows),
         'wrong_directions':sum(r[1] is not None and r[1]!=r[2] for r in rows),
         'median_seconds':median(r[-1] for r in rows),'median_entries':median(r[4] for r in rows),
         'median_log2_layout_width':median(log2(r[6]) for r in rows)}
    print(out,flush=True)
    (here/'data'/f'{tag}.json').write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':
    cmd=argparse.ArgumentParser()
    cmd.add_argument('bits',type=int,nargs='+')
    cmd.add_argument('--cohort',choices=('fresh','previous'),default='fresh')
    cmd.add_argument('--budget',type=int,default=65536)
    cmd.add_argument('--plain',action='store_true')
    args=cmd.parse_args()
    for b in args.bits:
        run(b,args.cohort,args.budget,not args.plain)
