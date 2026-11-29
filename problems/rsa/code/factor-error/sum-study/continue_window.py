"""Extend an exhausted sum interval without searching its interior again."""
import csv
import json
from pathlib import Path
from statistics import median
from time import perf_counter
from sum_search import balanced_domain, plan_window, search

here=Path(__file__).resolve().parent


def extend(bits, cap=1<<20):
    initial=here/'data'/f'fresh-{bits}-crt-65536.csv'
    rows=[]
    for row in csv.DictReader(initial.open()):
        n=int(row['N_hex'],16)
        p=int(row['recovered_p']) if row['recovered_p'] else None
        first_found=p is not None
        used=int(row['list_entries_used'])
        elapsed=float(row['seconds'])
        sign=row['above']=='True' if row['above'] else None
        if p is None:
            start,end,split=balanced_domain(n,bits//2)
            resume=min(start+int(row['max_window_width']),end)
            t0=perf_counter()
            if resume<end and cap-used>=3:
                plan=plan_window(n,end-resume,cap-used)
                r=search(n,resume,end-resume,plan)
                p=r.p
                used+=r.baby_entries+r.giant_lookups
                if p is not None:
                    sign=(p**4 << bits)>n**3
                elif r.stop>=split:
                    sign=False
            elapsed+=perf_counter()-t0
        rows.append([row['N_hex'],first_found,p,sign,used,elapsed])
    # Factor labels first enter this calculation after all results are frozen.
    labels={n:int(p,16) for n,p in (line.split() for line in (here/'data'/f'fresh-{bits}.txt').read_text().splitlines())}
    for n_hex,_,p,sign,used,_ in rows:
        true_p=labels[n_hex]
        assert used<=cap and (p is None or p==true_p)
        assert sign is None or sign==((true_p**4 << bits)>int(n_hex,16)**3)
    tag=f'fresh-{bits}-extended-{cap}'
    with (here/'data'/f'{tag}.csv').open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['N_hex','first_pair','confirmed_p','above','total_list_entries','combined_seconds'])
        writer.writerows(rows)
    out={'bits':bits,'cap':cap,'count':len(rows),'exact':sum(r[2] is not None for r in rows),
         'direction':sum(r[3] is not None for r in rows),'wrong':0,
         'max_entries':max(r[4] for r in rows),'median_entries':median(r[4] for r in rows),
         'median_seconds_two_phases':median(r[5] for r in rows)}
    (here/'data'/f'{tag}.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)


if __name__=='__main__':
    import sys
    for b in map(int,sys.argv[1:]):
        extend(b)
