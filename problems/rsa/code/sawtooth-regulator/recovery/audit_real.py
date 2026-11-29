"""Independently replay the target's rational-ratio sieve using the general quadratic progression filter."""
import argparse,json,subprocess
from concurrent.futures import ThreadPoolExecutor
from itertools import repeat
from math import isqrt
from time import perf_counter
from pathlib import Path
from ratio_search import HERE,slopes


def audit(exe,n,k,width):
    first=1+isqrt(k*n-1)
    c=first*first-k*n
    inp=f"{c} {2*first} 1 {width} 0 {(width+63)//64}\n"
    report=subprocess.run([str(exe)],input=inp,text=True,capture_output=True,check=True).stdout.splitlines()
    hits=[int(z.split()[1]) for z in report if z.startswith("hit ")]
    counted=[z for z in report if z.startswith("counts ")]
    assert len(counted)==1
    _,surv,exact,squares=counted[0].split()
    assert int(squares)==len(hits)
    return [k,int(surv),int(exact),hits]


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe",type=Path)
    parser.add_argument("--take",type=int)
    parser.add_argument("--workers",type=int,default=5)
    args=parser.parse_args()
    n=int(json.loads((HERE/"number-15.json").read_text())["n"])
    ks=list(dict.fromkeys(u*v for u,v in slopes(n,384)))
    if args.take:ks=ks[:args.take]
    width=1<<33
    start=perf_counter()
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        rows=list(pool.map(audit,repeat(args.exe.resolve()),repeat(n),ks,repeat(width)))
    summary=dict(multipliers=len(rows),width=width,total_levels=len(rows)*width,
                 survivors=sum(r[1] for r in rows),exact_checks=sum(r[2] for r in rows),
                 square_hits=sum(len(r[3]) for r in rows),seconds=round(perf_counter()-start,6))
    if not args.take:
        assert summary["square_hits"]==0
        (HERE/"real-replay.json").write_text(json.dumps(dict(summary=summary,by_multiplier=rows),separators=(",",":"))+"\n")
    print(summary)
