"""Reproduce the arithmetic exclusion for the fixed input #21."""
from dataclasses import asdict
from decimal import Decimal as D, localcontext
from pathlib import Path
from time import perf_counter
import argparse
import json

from sum_search import balanced_domain, ceil_div, ceil_sqrt, exclude, plan_window

here=Path(__file__).resolve().parent


def run(budget):
    n=int(json.loads((here.parent/'interval-study'/'cases.json').read_text())['21']['N'])
    previous=json.loads((here.parent/'interval-study'/'gap_verification.json').read_text())
    a,end,split=balanced_domain(n,1024)
    plan=plan_window(n,end-a,budget)
    print('plan',plan,'list entries',plan.cost,'window',plan.width,flush=True)
    now=perf_counter()
    result=exclude(n,a,end-a,plan,base=2,fingerprint_bits=80)
    elapsed=perf_counter()-now
    out={'budget':budget,'plan':asdict(plan),'result':asdict(result),'seconds':elapsed}
    if result.disjoint:
        h=result.stop
        d=ceil_sqrt(h*h-n)
        pmax=h-d
        pmax-=pmax%2==0
        with localcontext() as ctx:
            ctx.prec=80
            # asinh(v) loses precision if evaluated as ln(v+sqrt(1+v^2)) at small v.
            # For reporting tiny log-measure, use binary asinh on the stable ratio.
            from math import asinh, sqrt, log1p
            upper_u=-.5*log1p((n-(1<<2048))/(1<<2048))
            measure=asinh(sqrt((h*h-n)/n))/upper_u
            out.update({'covered_H':result.stop-result.start,'goal_H_for_midpoint':split-a,
                        'goal_H_for_full_band':end-a,'gap_at_least':2*d,'smaller_factor_at_most':pmax,
                        'gap_gain':float(D(2*d)/D(previous['gap_lower_bound'])),
                        'sum_coverage_gain':(result.stop-result.start)/previous['ordinary_fermat_positions_checked'],
                        'fraction_log_factor_band':measure,
                        'remaining_width_ratio_to_first_direction':(split-a)/(result.stop-a)})
        required=1+ceil_div(split-a,plan.period)
        out['fixed_wheel_minimum_entries_for_midpoint']=ceil_sqrt(
            4*plan.left.classes*plan.right.classes*required)
    return out


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--budget',type=int,default=1<<24)
    args=ap.parse_args()
    out=run(args.budget)
    (here/f'case21-{args.budget}.json').write_text(json.dumps(out,indent=2)+'\n')
    print('done',out['seconds'],out['result']['disjoint'],out.get('gap_gain'),out.get('fraction_log_factor_band'),flush=True)
