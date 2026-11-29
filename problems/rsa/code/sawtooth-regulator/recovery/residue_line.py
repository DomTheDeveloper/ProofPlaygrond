"""Exploit real and modular constraints on up+vq for an explicitly supplied low-bit hypothesis."""
from fractions import Fraction
from math import gcd,isqrt
import subprocess
from affine_products import reconstruct,val2
from lift import domain,ceildiv


def levels(n,u,v,K,a):
    L,U,_,_=domain(n)
    vals=[Fraction(u*x*x+v*n,x) for x in (L,U)]
    least,most=min(vals),max(vals)
    lo,hi=ceildiv(least.numerator,least.denominator),most.numerator//most.denominator
    if u>0 and u*L*L<=v*n<=u*U*U:
        lo=1+isqrt(4*u*v*n-1)
    G=gcd(K,u*a*a-v*n)
    step=K*G
    residue=(u*a+v*n*pow(a,-1,step))%step
    first=lo+(residue-lo)%step
    num=max(0,1+(hi-first)//step)
    return dict(u=u,v=v,first=first,step=step,count=num,lo=lo,hi=hi,G=G)


def decode(n,bits,a,exe,limit=1<<32):
    K=1<<bits
    a%=K
    z=n*pow(a*a,-1,K)%K
    slopes={(1,1),(-1,1),(0,1)}
    for d in range(4,bits+1):
        r=reconstruct(z,d)
        if r is not None and r[1]>0:
            slopes.add(r)
    searches=[levels(n,u,v,K,a) for u,v in slopes]
    best=min(searches,key=lambda z:(z["count"],abs(z["u"])+z["v"],z["u"],z["v"]))
    row=dict(bits=bits,residue=a,slopes=len(slopes),best=best,answer=None)
    if best["count"]>limit:
        row["status"]="over_budget"
        return row
    row["status"]="decided"
    if best["count"]==0:return row
    u,v,t,step,count=(best[j] for j in ("u","v","first","step","count"))
    if u==0:
        lo,hi,Q,S=domain(n)
        for i in range(count):
            q=t+step*i
            if q>1 and n%q==0 and Q<=q<=S and n//q%K==a:
                row["answer"]=[n//q,q]
                break
        return row
    coeff=[t*t-4*u*v*n,2*t*step,step*step]
    power=min(val2(x) for x in coeff if x)
    power-=power%2
    reduced=[x>>power for x in coeff]
    if reduced[0]<0:raise ValueError("unexpected negative initial discriminant")
    payload=" ".join(map(str,[*reduced,count,0,(count+63)//64]))+"\n"
    lines=subprocess.run([str(exe)],input=payload,text=True,capture_output=True,check=True).stdout.splitlines()
    hits=[]
    for line in lines:
        w=line.split()
        if w[0]=="hit":hits.append(int(w[1]))
        else:
            row["sieve_survivors"],row["square_tests"],hit_count=map(int,w[1:])
            assert hit_count==len(hits)
    row["ordinary_square_indices"]=hits
    for i in hits:
        T=t+step*i
        D=T*T-4*u*v*n
        B=isqrt(D)
        assert B*B==D
        for d in (B,-B):
            if (T+d)%(2*u) or (T-d)%(2*v):continue
            p,q=(T+d)//(2*u),(T-d)//(2*v)
            if p*q==n and p>q>1 and p%K==a:
                row["answer"]=[p,q]
    return row
