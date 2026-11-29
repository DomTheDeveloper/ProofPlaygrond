"""Re-use the previous educational search kernel for matched, blinded toy products."""
import csv
import json
import sys
from functools import lru_cache
from math import prod
from pathlib import Path
from statistics import median
from time import perf_counter
from layouts import FLAGS, Layout, PRIMES

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'sum-study'))
from sum_search import Plan, Wing, balanced_domain, half_sums, plan_window, search
from uniform import total_width_bound


@lru_cache(maxsize=None)
def portfolio(budget):
    records=json.loads((HERE/'portfolios.json').read_text())
    rows=next(row for row in records if row['budget']==budget)
    def layout(item):
        left,right,k,l=item
        return Layout(tuple(left),tuple(right),k,l)
    return ([layout(row) for row in rows['plans']], [layout(row) for row in rows['individual_plans']])


def select(n,wanted,budget,previous,*,compact=False):
    plans,individual=portfolio(budget)
    mask=sum((pow(n%p,(p-1)//2,p)==1)<<i for i,p in enumerate(FLAGS))
    designs=plans+[individual[mask]]
    candidates=[] if compact else [previous]
    for design in designs:
        def wing(mods):
            return Wing(mods,prod(mods),prod(len(half_sums(n,m)) for m in mods))
        left,right=wing(design.left),wing(design.right)
        # The proof uses the listed repetition counts. Trimming either side
        # is optional when a shorter window suffices for this particular N.
        required=(wanted+left.period*right.period-1)//(left.period*right.period)+1
        for k in range(1,design.k+1):
            l=min(design.l,(required+k-1)//k)
            choice=Plan(left,right,k,l)
            if choice.width>0 and choice.cost<=budget:
                candidates.append(choice)
    return max(candidates,key=lambda x:(min(wanted,x.width),-x.cost))


def run_one(n,bits,budget,mode):
    start,end,split=balanced_domain(n,bits//2)
    for prime in (2,*PRIMES):
        if n%prime==0:
            pair=min(prime,n//prime)
            return pair,(pair**4<<bits)>n**3,0,0
    old=plan_window(n,end-start,budget) if mode!='proof' else None
    if mode=='resized':
        from resized import select_resized
        plan=select_resized(n,end-start,budget,old)
    elif mode=='old': plan=old
    else: plan=select(n,end-start,budget,old,compact=mode=='proof')
    result=search(n,start,end-start,plan)
    if result.p is not None:
        sign=(result.p**4<<bits)>n**3
    elif result.stop>=end:
        raise ValueError("empty complete interval for promised semiprime")
    elif result.stop>=split or plan.width >= (total_width_bound(bits//2)+3)//4:
        sign=False
    else:
        sign=None
    return result.p,sign,result.baby_entries+result.giant_lookups,plan.width


def benchmark(bits,budget,modes=('old','new')):
    prefix='replication' if 'resized' in modes else 'fresh'
    inputs=(HERE/'data'/f'{prefix}-{bits}.txt').read_text().splitlines()
    rows=[]
    for i,line in enumerate(inputs):
        n=int(line.split()[0],16)
        record={}
        for mode in (modes if i%2==0 else modes[::-1]):
            t=perf_counter()
            p,s,entries,width=run_one(n,bits,budget,mode)
            record[mode]=(p,s,entries,width,perf_counter()-t)
        rows.append(record)
    # Labels enter only after both procedures finish the entire cohort.
    summary={}
    for mode in modes:
        decisions=[row[mode] for row in rows]
        for line,(p,s,count,width,t) in zip(inputs,decisions):
            n,label=(int(v,16) for v in line.split())
            assert p is None or p==label and p*(n//p)==n
            assert s is None or s==((label**4<<bits)>n**3)
            assert count<=budget
        summary[mode]={'pairs':sum(r[0] is not None for r in decisions),
                       'directions':sum(r[1] is not None for r in decisions),
                       'median_s':median(r[4] for r in decisions),'entries_max':max(r[2] for r in decisions)}
    stem=f'{bits}-{budget}-'+'-'.join(modes)
    with (HERE/'data'/f'{stem}.csv').open('w',newline='') as stream:
        w=csv.writer(stream)
        w.writerow(['N_hex','mode','p','above','entries','width','seconds'])
        for line,row in zip(inputs,rows):
            for mode in modes: w.writerow([line.split()[0],mode,*row[mode]])
    out={'bits':bits,'budget':budget,'cases':len(rows),'results':summary}
    (HERE/'data'/f'{stem}.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)


if __name__=='__main__':
    benchmark(int(sys.argv[1]),int(sys.argv[2]),tuple(sys.argv[3:]) or ('old','new'))
