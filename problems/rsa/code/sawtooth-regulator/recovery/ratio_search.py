"""Try every public reduced odd slope in the balanced range up to the chosen height."""
import argparse
from math import gcd, isqrt
from pathlib import Path
import json
import subprocess
from time import perf_counter

HERE=Path(__file__).resolve().parent


def slopes(n, height):
    bits=(n.bit_length()+1)//2
    upper=(1<<bits)-1
    return [(u,v) for v in range(1,height+1,2) for u in range(1,v+1,2)
            if gcd(u,v)==1 and v*n<=u*upper**2]


def all_weight_pairs(multipliers):
    """Return every oriented way to distribute a multiplier over the two factors."""
    pairs = []
    for k in sorted(set(multipliers)):
        for first in range(1, isqrt(k) + 1):
            if k % first:
                continue
            second = k // first
            pairs.append((first, second))
            if first != second:
                pairs.append((second, first))
    return pairs


def covered(n,pairs,width):
    lower=isqrt(n)+1
    upper=(1<<((n.bit_length()+1)//2))-1
    intervals=[]
    for u,v in pairs:
        lo=1+isqrt(u*v*n-1)
        top=lo+width-1
        root=isqrt(top*top-u*v*n)
        x=max(lower,-((root-top)//u))
        y=min(upper,(top+root)//u)
        if x<=y:
            intervals.append((x,y))
    merged=[]
    for x,y in sorted(intervals):
        if merged and x<=merged[-1][1]+1:
            merged[-1]=(merged[-1][0],max(y,merged[-1][1]))
        else:
            merged.append((x,y))
    return dict(distinct_intervals=len(merged),candidates=sum(y-x+1 for x,y in merged),
                odd_candidates=sum((y+1)//2-x//2 for x,y in merged),
                first=list(merged[0]) if merged else None,last=list(merged[-1]) if merged else None)


def search(n,executable,height,width):
    pairs=slopes(n,height)
    multipliers=list(dict.fromkeys(u*v for u,v in pairs))
    payload=f"{n} {width} {len(multipliers)}\n"+" ".join(map(str,multipliers))+"\n"
    start=perf_counter()
    out=subprocess.run([str(executable)],input=payload,text=True,capture_output=True,check=True).stdout
    secs=perf_counter()-start
    factor=None
    for line in out.splitlines():
        parts=line.split()
        if parts[0]=="factor":
            k,offset,d=map(int,parts[1:])
            assert 1<d<n and n%d==0
            a=isqrt(k*n-1)+1+offset
            b=isqrt(a*a-k*n)
            assert b*b==a*a-k*n and d in (gcd(n,a+b),gcd(n,a-b))
            p,q=max(d,n//d),min(d,n//d)
            factor=dict(p=p,q=q,k=k,offset=offset,A=a,B=b)
        elif parts[0]=="counts":
            visits,passed,tests,squares=map(int,parts[1:])
    assert 1<=visits<=len(multipliers)
    if factor is None:
        assert visits==len(multipliers)
    return dict(height=height,width=width,possible_slopes=len(pairs),distinct_multipliers=len(multipliers),
                visited=visits,modular_candidates=passed,integer_square_tests=tests,squares=squares,
                answer=factor,coverage=covered(n,pairs,width) if factor is None else None,
                seconds=round(secs,6))


def test_small(executable):
    checked=0
    for n in (15,21,33,35,55,65,77,85,91,95,119,133,143,187,221,247,323,437,667,1763):
        ks=list(range(1,31))
        width=113
        data=f"{n} {width} {len(ks)}\n"+" ".join(map(str,ks))+"\n"
        lines=subprocess.run([str(executable),"--all"],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
        got={(int(z[1]),int(z[2])) for line in lines if (z:=line.split())[0]=="factor"}
        want=set()
        for k in ks:
            lo=isqrt(k*n-1)+1
            for d in range(width):
                a=lo+d
                c=a*a-k*n
                b=isqrt(c)
                if b*b==c and any(1<gcd(n,a+i)<n for i in (b,-b)):
                    want.add((k,d))
        assert got==want,(n,got^want)
        checked+=len(ks)*width
    print(checked,"individual discriminants checked against direct enumeration")


if __name__=="__main__":
    from concurrent.futures import ProcessPoolExecutor,as_completed
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("executable",type=Path)
    ap.add_argument("--number",type=int)
    ap.add_argument("--height",type=int,default=384)
    ap.add_argument("--bits",type=int,default=33)
    ap.add_argument("--workers",type=int,default=4)
    ap.add_argument("--test",action="store_true")
    args=ap.parse_args()
    exe=args.executable.resolve()
    if args.test:
        test_small(exe)
    elif args.number:
        print(json.dumps(search(args.number,exe,args.height,1<<args.bits),indent=2))
    else:
        rows=json.loads((HERE/"inputs.json").read_text())
        dest=HERE/"ratio-results"
        dest.mkdir(exist_ok=True)
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            jobs={pool.submit(search,r["n"],exe,args.height,1<<args.bits):r["id"] for r in rows}
            for job in as_completed(jobs):
                ident=jobs[job]
                result=job.result()
                (dest/(ident+".json")).write_text(json.dumps(result,indent=2)+"\n")
                print(ident, bool(result["answer"]),result["visited"],result["seconds"],flush=True)
