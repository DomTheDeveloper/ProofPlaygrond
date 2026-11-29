"""Search one predetermined weighted-sum family using only the supplied product."""
import argparse
import json
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter

HERE = Path(__file__).resolve().parent
S = 494


def root_odd(d, bits):
    if d%8 != 1:
        raise ValueError("Odd part must be 1 modulo 8")
    r=1
    for k in range(3,bits):
        if (r*r-d) % (1 << (k+1)):
            r += 1 << (k-1)
    return r


def select_slope(n, midpoint):
    for u in range(1,100001,2):
        center=u*midpoint*midpoint//n
        for v in range(max(1,center-1),center+3):
            if (v*u*n)%8==1 and gcd(u,v)==gcd(u*v,n)==1:
                if abs(v*n-u*midpoint*midpoint)*(1<<22) < u*midpoint*midpoint:
                    return u,v
    raise ValueError("No slope in the search range")


def interleaved(limit):
    yield 0
    for delta in range(1,limit+1):
        yield delta
        yield -delta


def search(n, radius):
    t=perf_counter()
    lower,upper=isqrt(n)+1,(1<<1024)-1
    m=(lower+upper)//2
    u,v=select_slope(n,m)
    h=u*v*n
    stride=1<<(2*S+2)
    residue=root_odd(h+(1<<(2*S)),2*S+3)
    x=h+(h>>34)
    near=1+isqrt(x-1)
    center=near+(residue-near)%stride
    real_lines=0
    crossing=0
    squares=0
    examined=0
    answer=None
    for k in interleaved(radius):
        examined+=1
        a=center+k*stride
        d=a*a-h
        if d<=0:
            continue
        real_lines+=1
        crosses=(u*m-a)**2 < d
        crossing+=crosses
        # Remove the known exact square power of two before testing the odd part.
        odd=d>>(2*S)
        r=isqrt(odd)
        if r*r != odd:
            continue
        squares+=1
        z=r<<S
        assert z*z==d
        for b in (z,-z):
            if (a+b)%u or (a-b)%v:
                continue
            p,q=(a+b)//u,(a-b)//v
            if p>q>1 and p*q==n and lower<=p<=upper:
                answer=dict(p=p,q=q,A=a,offset=k,side="L" if p<=m else "R")
                break
        if answer:
            break
    return dict(u=u,v=v,radius=radius,examined=examined,positive_2adic_squares=real_lines,
                roots_straddling_midpoint=crossing,ordinary_squares=squares,answer=answer,
                seconds=round(perf_counter()-t,6))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--number",type=int)
    ap.add_argument("--radius",type=int,default=65536)
    args=ap.parse_args()
    if args.number:
        print(json.dumps(search(args.number,args.radius),indent=2))
    else:
        products={"number-15":int(json.loads((HERE/"number-15.json").read_text())["n"])}
        for file in sorted(HERE.glob("case-line-*.json")):
            row=json.loads(file.read_text())
            products[row["label"]]=row["n"]
        results={}
        for label,n in products.items():
            result=search(n,1048576 if label=="number-15" else args.radius)
            results[label]=result
            print(label,result["examined"],result["roots_straddling_midpoint"],
                  result["answer"]["offset"] if result["answer"] else None,flush=True)
        (HERE/"line-search.json").write_text(json.dumps(results,indent=2)+"\n")
