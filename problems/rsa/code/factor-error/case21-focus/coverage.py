"""Account for overlap between the previous exclusions and this case-21 study."""

import csv
import gzip
import json
from math import isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent


def merged(intervals):
    result=[]
    for lo,hi in sorted(intervals):
        if hi<lo: continue
        if result and lo<=result[-1][1]+1:
            result[-1]=(result[-1][0],max(result[-1][1],hi))
        else: result.append((lo,hi))
    return result


def counts(ranges,mid):
    def odds(lo,hi): return max(0,(hi+1)//2-lo//2) if lo<=hi else 0
    return [sum(odds(lo,min(mid,hi)) for lo,hi in ranges),
            sum(odds(max(mid+1,lo),hi) for lo,hi in ranges)]


def main():
    n=int(json.loads((HERE.parent/'interval-study'/'cases.json').read_text())['21']['N'])
    B=1<<1024;lo=(n+B-2)//(B-1);hi=isqrt(n);mid=isqrt(isqrt(n**3//B**2))
    prior=[]
    for file in ('case21_allocated.csv.gz','case21_intervals.csv.gz'):
        with gzip.open(HERE.parent/'interval-study'/file,'rt',newline='') as stream:
            for row in csv.DictReader(stream):
                if row['covered_lo'] and row['covered_hi']:
                    prior.append((int(row['covered_lo']),int(row['covered_hi'])))
    old=json.loads((HERE.parent/'sum-study'/'case21-16777216.json').read_text())
    assert old['result']['disjoint']
    prior.append((int(old['smaller_factor_at_most'])+1,hi))
    prior=merged(prior)
    fixed=prior.copy()
    data=json.loads((HERE/'grid-results.json').read_text());radius=1<<data['radius_bits']
    with gzip.open(HERE/'grid-certificates.csv.gz','rt',newline='') as stream:
        for row in csv.DictReader(stream):
            assert row['divisors']==''
            c=int(row['center']);fixed.append((c-radius,c+radius))
    directional=json.loads((HERE/'directional-bounds.json').read_text())['by_estimate']
    for row in directional.values():
        c=int(row['center']);fixed.append((c-int(row['left_radius']),c+int(row['right_radius'])))
    fixed=merged(fixed)
    assert all(lo<=left<=right<=hi for left,right in fixed)
    source=f'{n}\n{len(fixed)}\n'+''.join(f'{left} {right}\n' for left,right in fixed)
    with TemporaryDirectory() as temp:
        binary=Path(temp)/'check_ratios'
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'check_ratios.cpp'),'-lgmpxx','-lgmp','-o',str(binary)],check=True)
        audited=json.loads(subprocess.check_output([str(binary)],input=source,text=True))
    expected=json.loads((HERE/'ratio-results.json').read_text())['by_denominator'][-1]
    for key in ('slopes','square_hits','odd_positions','odd_at_or_below_midpoint','min_gap_over_denominator_numerator','slope_at_minimum'):
        assert expected[key]==audited[key]
    assert audited['static_intervals']==len(fixed)
    (HERE/'verified-ratios.json').write_text(json.dumps(audited,indent=2)+'\n')
    a=int(audited['odd_at_or_below_midpoint']);fa=[a,int(audited['odd_positions'])-a]
    a=int(audited['overlap_at_or_below_midpoint']);inter=[a,int(audited['overlap'])-a]
    initial=counts(prior,mid);static=counts(fixed,mid)
    combined=[s+v-d for s,v,d in zip(static,fa,inter)]
    gain=[v-s for s,v in zip(initial,combined)]
    result={'order':['p_at_or_below_midpoint','p_above_midpoint'], 'feasible_odd_positions':counts([(lo,hi)],mid),
            'previous_interval_union':initial,'static_including_new_grid_and_polynomials':static,
            'farey_odd_positions':fa,'farey_overlap_with_static':inter,'combined_union':combined,'new_odd_positions':gain}
    (HERE/'coverage.json').write_text(json.dumps(result,indent=2)+'\n')
    from decimal import Decimal
    print('net additional odd positions:',[f'{Decimal(x):.8E}' for x in gain])


if __name__=='__main__':main()
