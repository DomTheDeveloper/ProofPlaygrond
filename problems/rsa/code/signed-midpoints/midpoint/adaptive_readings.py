"""Calibration on fixed generated products using natural, unamplified nearest-integer derivatives."""
from collections import Counter
from decimal import Decimal as Dec
from math import isqrt
from pathlib import Path
from statistics import median
import json
from joint_characters import (characters, character_value, prime_list, integer_cut, signed_comparison,
                               add_equation, HALF, GUARD)

ROOT=Path(__file__).resolve().parent


def discriminant_data(bound):
    primes=prime_list(bound)
    prime_bit={p:1<<(i+1) for i,p in enumerate(primes)}
    # Factor squarefree *radicands*, retaining the parity vectors used by characters.
    squarefree=bytearray([1])*(bound+1)
    smallest=list(range(bound+1))
    for p in primes:
        if p*p>bound:break
        squarefree[p*p::p*p]=bytes((bound-p*p)//(p*p)+1)
        for m in range(p*p,bound+1,p):
            if smallest[m]==m:smallest[m]=p
    fundamental=bytearray(bound+1)
    for m in range(3,bound+1):
        if (-m)%4==1:
            fundamental[m]=squarefree[m]
        elif m%4==0 and (-(m//4))%4 in (2,3):
            fundamental[m]=squarefree[m//4]
    classes=[0]*(bound+1)
    for a in range(1,isqrt(bound//3)+1):
        for b in range(-a+1,a+1):
            minc=a+int(b<0)
            first=4*a*minc-b*b
            for m in range(first,bound+1,4*a):
                if fundamental[m]:classes[m]+=1
    result=[]
    for m in range(3,bound+1):
        if not fundamental[m]:continue
        rad=m if m%4 else m//4
        v=1
        while rad>1:
            p=smallest[rad];v|=prime_bit[p];rad//=p
        h=classes[m]
        assert h>=1
        mult=Dec(2)/3 if m==3 else Dec(1) if m==4 else Dec(2*h)
        result.append((m,v,mult))
    prior={-c.d:c for c in characters(2048)}
    for m,v,mu in result:
        if m in prior:
            assert v==prior[m].vector and mu==prior[m].multiplier
    return result,prior


def main():
    bound=65536
    table,prior=discriminant_data(bound)
    nums=json.loads((ROOT/"cohort-public.json").read_text())
    ans=json.loads((ROOT/"cohort-answers.json").read_text())
    rows={};missed=[];stopcounts=Counter()
    for name,raw in nums.items():
        n=int(raw);p,q=map(int,ans[name]);t=integer_cut(n)
        truth="left" if p<t else "right" if p>t else "equal"
        mid=Dec(n).ln()/2;delta=Dec(t).ln()-mid;logs=(Dec(p).ln(),Dec(q).ln())
        decoded={};round_cache={};forced=[];basis={};reads=0;latest=0
        for m,v,mu in table:
            if m in prior:
                ch=prior[m]
                if ch.table[n%m]!=-1:continue
                sig=ch.table[p%m]
            else:
                if character_value(-m,n%m)!=-1:continue
                sig=character_value(-m,p%m)
            reads+=1
            j=(mu,sig)
            if j not in round_cache:
                z=mu*logs[sig<0];y=round(z)
                assert HALF-abs(z-y)>GUARD
                round_cache[j]=y
            y=round_cache[j]
            if (mu,y) not in decoded:
                decoded[mu,y]=signed_comparison(mu,y,mid,delta)
            direction,b=decoded[mu,y]
            cert=[[-m,y]]
            how="single"
            if direction is None and b is not None:
                i=len(forced);forced.append([-m,y])
                dep=add_equation(basis,v,b,1<<i)
                if dep:
                    direction="left";how="joint"
                    cert=[row for j,row in enumerate(forced) if (dep>>j)&1]
            if direction is not None:
                assert direction==truth
                rows[name]={"last_abs_D":m,"readings_used":reads,"first_certificate_type":how,
                            "direction":direction,"certificate":cert}
                stopcounts[how]+=1
                break
        else:missed.append(name)
    k=[v["readings_used"] for v in rows.values()];ds=[v["last_abs_D"] for v in rows.values()]
    worst=max(rows,key=lambda key:rows[key]["last_abs_D"])
    summary={"source":"supplied readings synthesized from disclosed factors","study_size":len(nums),
             "largest_family_considered":bound,"decided":len(rows),"missed":missed,
             "total_oracle_calls":sum(k),"first_certificate_types":stopcounts,
             "readings_used_min_median_max":[min(k),median(k),max(k)],
             "abs_D_at_decision_min_median_max":[min(ds),median(ds),max(ds)],
             "first_decisions_by_bound":{str(b):sum(d<=b for d in ds) for b in [32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536]},
             "last_case":[worst,rows[worst]]}
    (ROOT/"results"/"adaptive-summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    (ROOT/"results"/"adaptive-cases.json").write_text(json.dumps(rows,separators=(",",":"))+"\n")
    print(summary,flush=True)
if __name__=="__main__":main()
