"""Test a learned factor-residue hypothesis across every admissible rational slope."""
from functools import reduce
from math import gcd,isqrt
from itertools import combinations
import argparse,json
from pathlib import Path
from time import perf_counter

from ratio_search import HERE,slopes


def search(n,K,a,height,width):
    start=perf_counter()
    if K<2 or gcd(a,K)!=1 or gcd(n,K)!=1:
        raise ValueError("not a unit residue")
    inv=pow(a,-1,K*K)
    b=(n*inv)%(K*K)
    visited=positions=basic_positions=0
    gain={}
    for u,v in slopes(n,height):
        visited+=1
        k=u*v
        lo=1+isqrt(k*n-1)
        G=gcd(K,u*a*a-v*n)
        mod=K*G
        s=(u*a+v*b)%mod
        g=gcd(2,mod)
        gain[str(G)]=gain.get(str(G),0)+1
        if s%g:continue
        step=mod//g
        r=(s//g)*pow(2//g,-1,step)%step
        first=lo+(r-lo)%step
        base_step=K//gcd(2,K)
        base_start=lo+(r-lo)%base_step
        basic_positions+=max(0,1+(lo+width-1-base_start)//base_step)
        for A in range(first,lo+width,step):
            positions+=1
            D=A*A-k*n
            B=isqrt(D)
            if B*B!=D:continue
            for sign in (B,-B):
                if (A+sign)%u or (A-sign)%v:continue
                p,q=(A+sign)//u,(A-sign)//v
                if p*q==n and p>q>1 and p%K==a%K:
                    return dict(visited=visited,positions=positions,base_positions=basic_positions,
                                answer=[p,q],witness=[u,v,A,B,G],seconds=round(perf_counter()-start,6),
                                height=height,width=width)
    return dict(visited=visited,positions=positions,base_positions=basic_positions,
                answer=None,seconds=round(perf_counter()-start,6),height=height,width=width,
                slope_counts_by_gcd=gain)


def check_taylor():
    total=0
    for p,q in combinations((3,5,7,11,13,17,19,23,29,31,37,41,43),2):
        p,q=q,p
        n=p*q
        for K in (4,8,9,14,16,21,30,32,55,64):
            if gcd(K,n)>1:continue
            a=p%K
            b=n*pow(a,-1,K*K)%(K*K)
            for u in range(1,10,2):
                for v in range(u,14,2):
                    G=gcd(K,u*a*a-v*n)
                    assert (u*p+v*q-u*a-v*b)%(K*G)==0
                    total+=1
    return total


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n",type=int)
    ap.add_argument("--K",type=int)
    ap.add_argument("--a",type=int)
    args=ap.parse_args()
    if args.n:
        print(json.dumps(search(args.n,args.K,args.a,384,1<<33),indent=2))
    else:
        public=json.loads((HERE/"inputs.json").read_text())
        nref={r["id"]:r["n"] for r in public}
        # Sorting opaque IDs fixes the three training cases. Only their recovered factors enter K and a.
        positives=[]
        for item in public:
            result=json.loads((HERE/"ratio-results"/(item["id"]+".json")).read_text())
            if result["answer"]:positives.append(item["id"])
        positives.sort()
        training=positives[:3]
        answers=[json.loads((HERE/"ratio-results"/(k+".json")).read_text())["answer"] for k in training]
        diffs=[abs(r[c]-answers[0][c]) for r in answers[1:] for c in ("p","q")]
        K=reduce(gcd,diffs)
        a=answers[0]["p"]%K
        out=dict(training=training,K=K,a=a,small_congruence_tests=check_taylor(),predictions={})
        # All other members of the original public mixture are tested, including the actual target.
        for row in public:
            if row["id"] not in training:
                out["predictions"][row["id"]]=search(row["n"],K,a,384,1<<33)
        target=int(json.loads((HERE/"number-15.json").read_text())["n"])
        out["target_deeper"]=search(target,K,a,1024,1<<40)
        (HERE/"residue-transfer.json").write_text(json.dumps(out,indent=2)+"\n")
        print("trained modulus",K,"residue",a,"correct held-out splits",
              sum(r["answer"] is not None for r in out["predictions"].values()))
        print("target deeper",out["target_deeper"]["visited"],out["target_deeper"]["positions"],
              out["target_deeper"]["answer"],out["target_deeper"]["seconds"])
