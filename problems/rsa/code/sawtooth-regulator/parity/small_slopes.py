"""Audit every primitive odd ordered slope up to a fixed height for a dyadic factor discrepancy."""
import argparse
import json
from math import gcd,isqrt
from time import perf_counter

from blind_lines import HERE,root_odd


def sweep(n,height,j):
    start=perf_counter()
    e=2*j-2
    step=1<<(e-1)
    shift=1<<(e-2)
    # Every integer square is retained by these two modular filters.
    mod1=64*3*5*7*11
    mod2=13*17*19
    squares1={r*r%mod1 for r in range(mod1)}
    squares2={r*r%mod2 for r in range(mod2)}
    lo,hi=isqrt(n)+1,(1<<((n.bit_length()+1)//2))-1
    roots={}
    primitive=inadmissible=candidate_count=checked=0
    witnesses=[]
    for u in range(1,height+1,2):
        for v in range(1,height+1,2):
            if gcd(u,v)!=1:
                continue
            assert gcd(u*v,n)==1
            primitive+=1
            V=u*v*n
            if V%8!=1:
                inadmissible+=1
                continue
            if u*v not in roots:
                roots[u*v]=root_odd(V,e)%step
            r=roots[u*v]
            amin=1+isqrt(V-1)
            amax=max((u*p*p+v*n)//(2*p) for p in (lo,hi))
            local=0
            for rr in (r,-r):
                first=amin+(rr-amin)%step
                count=max(0,(amax-first)//step+1)
                local+=count
                z0=(first*first-V)>>e
                zmod=z0%mod1
                change=(first+shift)%mod1
                grow=(2*shift)%mod1
                for t in range(count):
                    if zmod in squares1:
                        z=(shift*t+first)*t+z0
                        if z%mod2 in squares2:
                            checked+=1
                            s=isqrt(z)
                            if s*s==z:
                                A=first+step*t
                                B=s<<(j-1)
                                for b in (B,-B):
                                    if (A+b)%u or (A-b)%v:
                                        continue
                                    p,q=(A+b)//u,(A-b)//v
                                    if p>q>1 and lo<=p<=hi and p*q==n:
                                        witnesses.append(dict(u=u,v=v,p=p,q=q))
                    zmod=(zmod+change)%mod1
                    change=(change+grow)%mod1
            candidate_count+=local
    return dict(height=height,j=j,primitive_slopes=primitive,blocked_mod_8=inadmissible,
                surviving_slopes=primitive-inadmissible,weighted_sums=candidate_count,
                exact_square_tests=checked,factors=witnesses,seconds=round(perf_counter()-start,6))

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--height",type=int,default=127)
    ap.add_argument("--j",type=int,default=510)
    a=ap.parse_args()
    n=int(json.loads((HERE/"number-15.json").read_text())["n"])
    result=sweep(n,a.height,a.j)
    (HERE/f"small-slopes-{a.j}.json").write_text(json.dumps(result,indent=2)+"\n")
    print(result)
