import csv,json
from time import perf_counter
from statistics import median
from pathlib import Path
from minus3 import norm_arcs,eisenstein,factor_from_reps
o=Path(__file__).parent
# Validate arc boundaries on inputs with arbitrary representation counts as well.
for n in range(7,50001,6):
    assert norm_arcs(n,all_reps=True)[0]==eisenstein(n,all_reps=True,sieve=False)[0],n
stats=[]
with (o/'trials.csv').open() as f:rows=list(csv.DictReader(f))
for r in rows:
    n=int(r['n'])
    t=perf_counter();reps,blocks,lines=norm_arcs(n);elapsed=perf_counter()-t
    assert bool(reps)==bool(int(r['split']))
    allr,nb,nl=norm_arcs(n,all_reps=True)
    assert len(allr)==2*int(r['split'])
    if allr:assert factor_from_reps(n,allr)==tuple(sorted(map(int,(r['p'],r['q']))))
    r.update(arc_blocks=nb,arc_lines=nl,decision_arc_ms=elapsed*1000)
with (o/'arc-trials.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
for g in dict.fromkeys(r['group'] for r in rows):
    b=[r for r in rows if r['group']==g]
    stats.append(dict(group=g,total=len(b),median_full_lines=median(r['arc_lines'] for r in b),
      median_full_blocks=median(r['arc_blocks'] for r in b),median_full_coordinates=median(int(r['unsieved_full_tests']) for r in b),
      arc_median_ms=median(r['decision_arc_ms'] for r in b),sieve_median_ms=median(float(r['norm_ms']) for r in b),
      factoring_median_ms=median(float(r['factorint_ms']) for r in b)))
print(json.dumps(stats,indent=2))
(o/'arc-summary.json').write_text(json.dumps(stats,indent=2)+'\n')
