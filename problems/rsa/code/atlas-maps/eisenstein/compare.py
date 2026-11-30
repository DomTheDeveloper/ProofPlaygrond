"""Fresh-cache comparison on the 96 larger benchmark inputs, alternating method order."""
import csv,json
from pathlib import Path
from statistics import median
from time import perf_counter
from sympy import factorint
from sympy.ntheory.factor_ import factor_cache
from minus3 import norm_arcs
o=Path(__file__).parent
groups={}
for i,row in enumerate(csv.DictReader((o/'trials.csv').open())):
    if 'bit primes' not in row['group']:continue
    n=int(row['n']); expected=bool(int(row['split']))
    measured={}
    for m in (('arc','factor') if i%2 else ('factor','arc')):
        if m=='factor':
            factor_cache.cache_clear()
            t=perf_counter();fs=factorint(n);measured[m]=(perf_counter()-t)*1000
            assert bool(all(p%3==1 for p in fs))==expected
        else:
            t=perf_counter();reps,_,_=norm_arcs(n);measured[m]=(perf_counter()-t)*1000
            assert bool(reps)==expected
    groups.setdefault(row['group'],[]).append(measured)
res={g:{k:median(r[k] for r in group) for k in ('arc','factor')} for g,group in groups.items()}
(o/'fresh-comparison.json').write_text(json.dumps(res,indent=2)+'\n')
print(res)
