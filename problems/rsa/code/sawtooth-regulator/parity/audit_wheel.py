"""Check finite ranges and published witnesses, including planted squares at their full-scale indices."""
import argparse
import json
from math import isqrt
from pathlib import Path
from valuation_scan import HERE, check_segment
from blind_lines import root_odd


def load(filename):
    return json.loads((HERE/filename).read_text())


def review(data):
    n,u,v,j=(data[k] for k in ("n","u","v","j"))
    b=(n.bit_length()+1)//2
    l,r=isqrt(n)+1,(1<<b)-1
    vprod=u*v*n
    low,high=1+isqrt(vprod-1),max((u*x*x+v*n)//(2*x) for x in (l,r))
    assert (data["minimum_A"],data["maximum_A"])==(low,high)
    e=2*j-2
    step=1<<(e-1)
    rr=root_odd(vprod,e)
    classes=sorted((rr%step,-rr%step))
    assert len(set(classes))==2 and len(data["classes"])==2
    for c,rs in zip(data["classes"],classes):
        a=c["first"]
        assert a==low+(rs-low)%step and c["step"]==step
        assert c["count"]==max(0,1+(high-a)//step)
        pointer=0
        factors=[]
        for seg in c["segments"]:
            first,past=seg["words"]
            assert pointer==first<=past and len(seg["hits"])<=seg["square_checks"]<=seg["wheel_survivors"]
            pointer=past
            for t in seg["hits"]:
                assert 64*first<=t<min(c["count"],64*past)
                A=a+t*step
                D=A*A-vprod
                root=isqrt(D)
                assert root*root==D
                for B in (root,-root):
                    if (A+B)%u or (A-B)%v: continue
                    p,q=(A+B)//u,(A-B)//v
                    if l<=p<=r and p>q and p*q==n:
                        factors.append((p,q,A))
        assert pointer==(c["count"]+63)//64
        assert factors==[(f["p"],f["q"],f["A"]) for f in c["factors"]]
    assert data["total_candidates"]==sum(c["count"] for c in data["classes"])
    assert data["total_square_hits"]==sum(len(s["hits"]) for c in data["classes"] for s in c["segments"])
    assert data["total_gmp_checks"]==sum(s["square_checks"] for c in data["classes"] for s in c["segments"])
    assert data["total_wheel_survivors"]==sum(s["wheel_survivors"] for c in data["classes"] for s in c["segments"])


def localized(executable):
    controls=load("wheel-controls.json")
    count=0
    for label,data in controls.items():
        review(data)
        e=2*data["j"]-2
        vprod=data["u"]*data["v"]*data["n"]
        factors=[]
        for cl in data["classes"]:
            a=cl["first"]
            poly=((a*a-vprod)>>e,a,1<<(e-2))
            for seg in cl["segments"]:
                for hit in seg["hits"]:
                    first,past=max(0,hit//64-5),min((cl["count"]+63)//64,hit//64+6)
                    result=check_segment(executable,(poly,cl["count"],first,past))
                    direct=[]
                    for t in range(first*64,min(past*64,cl["count"])):
                        z=(poly[2]*t+poly[1])*t+poly[0]
                        if isqrt(z)**2==z:
                            direct.append(t)
                    assert sorted(result["hits"])==direct and hit in direct
                    count+=1
            factors.extend(cl["factors"])
        row=load("case-"+label+".json")
        assert len(factors)==1 and (factors[0]["p"],factors[0]["q"])==(row["p"],row["q"])
        diff=data["u"]*row["p"]-data["v"]*row["q"]
        assert (diff&-diff).bit_length()-1==495
    assert count==4
    print("Four planted full-scale square indices agreed with direct square tests on their neighborhoods")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("executable",type=Path)
    args=ap.parse_args()
    n=int(load("number-15.json")["n"])
    target_files=sorted(HERE.glob("wheel-[0-9]*.json"))+sorted(HERE.glob("valuation-[0-9]*.json"))
    for path in target_files:
        data=load(path.name)
        assert data["n"]==n and data["total_square_hits"]==0
        review(data)
    localized(args.executable.resolve())
    print("Exact candidate ranges and totals checked for",len(target_files),"target transcripts")
