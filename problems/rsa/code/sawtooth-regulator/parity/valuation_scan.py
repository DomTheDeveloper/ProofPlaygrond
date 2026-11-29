"""Enumerate every allowed weighted sum for a valuation bound across the full balanced bracket."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from math import gcd,isqrt
from pathlib import Path
import subprocess
from time import perf_counter
from blind_lines import root_odd

HERE=Path(__file__).resolve().parent


def check_segment(executable,args):
    polynomial,count,w0,w1=args
    message=" ".join(map(str,[*polynomial,count,w0,w1]))+"\n"
    out=subprocess.run([str(executable)],input=message,text=True,capture_output=True,check=True).stdout
    data=dict(words=[w0,w1],hits=[])
    for line in out.splitlines():
        fields=line.split()
        if fields[0]=="hit":
            data["hits"].append(int(fields[1]))
        else:
            assert fields[0]=="counts" and int(fields[3])==len(data["hits"])
            data["wheel_survivors"]=int(fields[1])
            data["square_checks"]=int(fields[2])
    return data


def run(n,u,v,j,executable,workers):
    start=perf_counter()
    V=u*v*n
    fbits=(n.bit_length()+1)//2
    lower,upper=isqrt(n)+1,(1<<fbits)-1
    amin=1+isqrt(V-1)
    amax=max((u*p*p+v*n)//(2*p) for p in (lower,upper))
    e=2*j-2
    step=1<<(e-1)
    r=root_odd(V,e)
    classes=[]
    for residue in sorted((r%step,-r%step)):
        first=amin+(residue-amin)%step
        count=max(0,1+(amax-first)//step)
        polynomial=((first*first-V)>>e,first,1<<(e-2))
        assert polynomial[0]*(1<<e)==first*first-V
        nwords=(count+63)//64
        inputs=[(polynomial,count,nwords*k//workers,nwords*(k+1)//workers) for k in range(workers)]
        with ThreadPoolExecutor(max_workers=workers) as pool:
            segments=list(pool.map(lambda a:check_segment(executable,a),inputs))
        hits=[]
        for seg in segments:
            for index in seg["hits"]:
                a=first+step*index
                d=a*a-V
                z=isqrt(d)
                assert z*z==d
                for b in (z,-z):
                    if (a+b)%u==0 and (a-b)%v==0:
                        p,q=(a+b)//u,(a-b)//v
                        if lower<=p<=upper and q<p and p*q==n:
                            hits.append(dict(p=p,q=q,A=a))
        classes.append(dict(first=first,step=step,count=count,segments=segments,factors=hits))
    return dict(n=n,u=u,v=v,j=j,minimum_A=amin,maximum_A=amax,classes=classes,
                total_candidates=sum(c["count"] for c in classes),
                total_wheel_survivors=sum(s["wheel_survivors"] for c in classes for s in c["segments"]),
                total_gmp_checks=sum(s["square_checks"] for c in classes for s in c["segments"]),
                total_square_hits=sum(len(s["hits"]) for c in classes for s in c["segments"]),
                elapsed_seconds=round(perf_counter()-start,6))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable",type=Path)
    parser.add_argument("--j",type=int,default=501)
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--test",action="store_true")
    parser.add_argument("--output-prefix",default="valuation")
    args=parser.parse_args()
    if args.test:
        # Check every returned square against brute force, spanning multiple 64-bit words.
        for c,l,q,num in ((0,0,1,15107),(1,2,1,1027),(5,7,16,9049),(1,15,64,10519)):
            poly=(c,l,q)
            rec=check_segment(args.executable.resolve(),(poly,num,0,(num+63)//64))
            direct=[t for t in range(num) if isqrt((q*t+l)*t+c)**2==(q*t+l)*t+c]
            assert sorted(rec["hits"])==direct
        print("Four sieve arrays agree with exhaustive square enumeration")
    elif args.j<4:
        raise ValueError("j must be at least 4")
    else:
        n=int(json.loads((HERE/"number-15.json").read_text())["n"])
        out=run(n,7505,8963,args.j,args.executable.resolve(),args.workers)
        (HERE/f"{args.output_prefix}-{args.j}.json").write_text(json.dumps(out,indent=2)+"\n")
        print({k:out[k] for k in ("j","total_candidates","total_wheel_survivors","total_gmp_checks","total_square_hits","elapsed_seconds")})
