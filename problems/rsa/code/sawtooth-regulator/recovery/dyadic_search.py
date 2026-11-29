"""Use record rational approximations to the first factor midpoint, then test a full valuation class."""
import argparse
from concurrent.futures import ProcessPoolExecutor,as_completed
from math import gcd,isqrt
from pathlib import Path
import json,subprocess
from time import perf_counter

from lift import domain
from ratio_search import HERE


def approximants(n,height):
    L,U,_,_=domain(n)
    m=(L+U)//2
    records=[]
    best_d,best_u=None,1
    for u in range(1,height+1,2):
        center=u*m*m//n
        r=pow(u*n,-1,8)
        down=center-(center-r)%8
        up=down+8
        while down>0 and gcd(down,u)>1:down-=8
        while up<=0 or gcd(up,u)>1:up+=8
        v=min([x for x in (down,up) if x>0],key=lambda x:(abs(x*n-u*m*m),x))
        assert u*v*n%8==1
        d=abs(v*n-u*m*m)
        if best_d is None or d*best_u<best_d*u:
            records.append((u,v))
            best_d,best_u=d,u
    return records


def odd_root(x,e):
    assert e>=3 and x%8==1
    r=1
    for i in range(3,e):
        if (r*r-x)%(1<<(i+1)):
            r+=1<<(i-1)
    assert (r*r-x)%(1<<e)==0
    return r


def progressions(n,u,v,limit):
    L,U,_,_=domain(n)
    prod=u*v*n
    lo=1+isqrt(prod-1)
    hi=max((u*p*p+v*n)//(2*p) for p in (L,U))
    span=hi-lo+1
    guess=max(4,(span.bit_length()-limit.bit_length()+4)//2)
    def make(j):
        e=2*j-2
        step=1<<(e-1)
        r=odd_root(prod,e)
        result=[]
        for residue in sorted((r%step,-r%step)):
            start=lo+(residue-lo)%step
            size=max(0,1+(hi-start)//step)
            result.append((start,size,step,e))
        return result
    while True:
        lanes=make(guess)
        if sum(t[1] for t in lanes)<=limit:break
        guess+=1
    while guess>4:
        prev=make(guess-1)
        if sum(t[1] for t in prev)>limit:break
        lanes=prev
        guess-=1
    return guess,lanes


def search_one(n,u,v,cap,exe):
    j,lanes=progressions(n,u,v,cap)
    results=[]
    factors=set()
    for first,size,step,e in lanes:
        coef0=(first*first-u*v*n)>>e
        assert coef0<<e==first*first-u*v*n
        # For A = first + 2^(e-1)*t, the quotient (A^2-uvN)/2^e is this polynomial.
        coeff=[coef0,first,1<<(e-2)]
        msg=" ".join(map(str,[*coeff,size,0,(size+63)//64]))+"\n"
        out=subprocess.run([str(exe)],input=msg,text=True,capture_output=True,check=True).stdout
        hits=[]
        for line in out.splitlines():
            vals=line.split()
            if vals[0]=="hit":hits.append(int(vals[1]))
            else:
                passed,exact,sq=map(int,vals[1:]);assert sq==len(hits)
        for t in hits:
            a=first+step*t
            d=a*a-u*v*n
            root=isqrt(d)
            assert root*root==d
            for z in (root,-root):
                if (a+z)%u or (a-z)%v:continue
                p,q=(a+z)//u,(a-z)//v
                if p*q==n and p>q>1:factors.add((p,q))
        results.append(dict(first=first,count=size,after_wheel=passed,square_tests=exact,squares=hits))
    return dict(u=u,v=v,j=j,candidates=sum(z["count"] for z in results),
                lanes=results,factors=[list(z) for z in sorted(factors)])


def search(n,height,cap,exe,all_records=False):
    t=perf_counter()
    drops=approximants(n,height)
    results=[]
    schedule=reversed(drops) if all_records else [drops[-1]]
    for u,v in schedule:
        result=search_one(n,u,v,cap,exe)
        results.append(result)
        if result["factors"]:break
    return dict(height=height,cap=cap,records=drops,runs=results,
                answer=results[-1]["factors"][0] if results[-1]["factors"] else None,
                seconds=round(perf_counter()-t,6))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("executable",type=Path)
    ap.add_argument("--number",type=int)
    ap.add_argument("--all-records",action="store_true")
    args=ap.parse_args()
    exe=args.executable.resolve()
    if args.number:
        print(json.dumps(search(args.number,8192,1<<43,exe,args.all_records),indent=2))
    else:
        rows=json.loads((HERE/"mixed-inputs.json").read_text())
        target=int(json.loads((HERE/"number-15.json").read_text())["n"])
        dest=HERE/"dyadic-results"
        dest.mkdir(exist_ok=True)
        with ProcessPoolExecutor(max_workers=4) as pool:
            jobs={}
            for r in sorted(rows,key=lambda r:r["n"]!=target):
                first=json.loads((HERE/"ratio-results"/(r["id"]+".json")).read_text())
                if first["answer"]:continue
                jobs[pool.submit(search,r["n"],8192,1<<43,exe,r["n"]==target)]=r["id"]
            for job in as_completed(jobs):
                result=job.result()
                (dest/(jobs[job]+".json")).write_text(json.dumps(result,indent=2)+"\n")
                print(jobs[job],bool(result["answer"]),len(result["runs"]),result["seconds"],flush=True)
