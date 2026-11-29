"""Decide a balanced factor-residue hypothesis by exact lattice counts and one quadratic."""
import argparse
import json
from math import gcd,isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent


def ceildiv(a,b):
    return -(-a//b)


def floor_sum(n,m,a,b):
    """Sum floor((a*i+b)/m) for 0 <= i < n, including signed coefficients."""
    if n<0 or m<=0:raise ValueError("invalid floor-sum bounds")
    out=0
    while True:
        q,a=divmod(a,m)
        out+=q*n*(n-1)//2
        q,b=divmod(b,m)
        out+=q*n
        top=a*n+b
        if top<m:return out
        n,b=divmod(top,m)
        m,a=a,m


def hit_count(n,K,d,s,H):
    """Count indices below n with (s+d*i) mod K in [0,H]."""
    return n+floor_sum(n,K,d,s)-floor_sum(n,K,d,s+K-1-H)


def domain(n):
    bits=(n.bit_length()+1)//2
    L,U=isqrt(n)+1,(1<<bits)-1
    return L,U,max(1<<(bits-1),ceildiv(n,U)),isqrt(n)


def threshold(n):
    L,U,Q,S=domain(n)
    for k in range(1,n.bit_length()+1):
        K=1<<k
        if ((U-L)//K)*((S-Q)//K)<K:
            return k
    raise AssertionError("No threshold")


def select(rank,W,K,d,s,H):
    low,high=0,W
    while low<high:
        m=(low+high)//2
        if hit_count(m+1,K,d,s,H)>=rank:
            high=m
        else:
            low=m+1
    return low,(s+d*low)%K


def quadratic(A,B,C):
    if not A:
        if not B:return []
        return [-C//B] if (-C)%B==0 else []
    D=B*B-4*A*C
    if D<0:return []
    z=isqrt(D)
    if z*z!=D:return []
    return sorted({w//(2*A) for w in (-B-z,-B+z) if w%(2*A)==0})


def recover(n,K,residue):
    if K<2 or n%2==0 or gcd(K,n)!=1 or gcd(residue,K)!=1:
        raise ValueError("require odd n and unit factor residue")
    a=residue%K
    L,U,Q,S=domain(n)
    inv=pow(a,-1,K)
    b=(n*inv)%K
    x0,x1=ceildiv(L-a,K),(U-a)//K
    y0,y1=ceildiv(Q-b,K),(S-b)//K
    W,H=x1-x0,y1-y0
    row=dict(K=K,p_residue=a,q_residue=b,W=W,H=H,answer=None)
    def finish(p,q):
        if L<=p<=U and Q<=q<=S and p*q==n and p%K==a and q%K==b:
            row["answer"]=[p,q]
    if W<0 or H<0:
        row.update(status="empty",count=0)
        return row
    if not W or not H:
        if not W:
            p=a+K*x0
            if n%p==0:finish(p,n//p)
        else:
            q=b+K*y0
            if n%q==0:finish(n//q,q)
        row["status"]="single_coordinate"
        return row
    if W*H>=K:
        row["status"]="area_bound_exceeded"
        return row
    d=(-b*inv)%K
    c=(n-a*b)//K
    s=(inv*c+d*x0-y0)%K
    total=hit_count(W+1,K,d,s,H)
    row.update(status="decided",count=total)
    if not total:return row
    i0,j0=select(1,W,K,d,s,H)
    p0,q0=a+K*(x0+i0),b+K*(y0+j0)
    if total==1:
        finish(p0,q0)
        return row
    i1,j1=select(total,W,K,d,s,H)
    h=gcd(i1-i0,j1-j0)
    dx,dy=(i1-i0)//h,(j1-j0)//h
    A=K*K*dx*dy
    B=K*(dx*q0+dy*p0)
    C=p0*q0-n
    D=B*B-4*A*C
    row.update(first=[i0,j0],last=[i1,j1],direction=[dx,dy],
               line=[-dy,dx,-dy*p0+dx*q0],discriminant_sign=(D>0)-(D<0))
    if D>=0:row["discriminant_square"]=(isqrt(D)**2==D)
    for t in quadratic(A,B,C):
        if 0<=t<=h:
            finish(p0+K*dx*t,q0+K*dy*t)
    return row


def checks():
    fchecks=0
    for m in range(1,19):
        for n in range(0,23,2):
            for a in range(-14,15,3):
                for b in range(-12,13,4):
                    assert floor_sum(n,m,a,b)==sum((a*i+b)//m for i in range(n))
                    fchecks+=1
    primes=[x for x in range(3,280,2) if all(x%p for p in range(3,isqrt(x)+1,2))]
    checks=undecided=positives=0
    for p in primes:
        for q in primes:
            if q>=p or q.bit_length()!=p.bit_length():continue
            n=p*q
            for K in [2,4,8,16,32,64]:
                for a in range(1,K,2):
                    out=recover(n,K,a)
                    if out["status"]=="area_bound_exceeded":
                        undecided+=1
                        continue
                    assert (out["answer"]==[p,q])==(p%K==a),(n,K,a,out)
                    positives+=out["answer"] is not None
                    checks+=1
    return dict(floor_sums=fchecks,decided_residue_checks=checks,correct_splits=positives,
                outside_sufficient_bound=undecided)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test",action="store_true")
    parser.add_argument("--n",type=int)
    parser.add_argument("--bits",type=int)
    parser.add_argument("--residue",type=int)
    args=parser.parse_args()
    if args.test:
        out=checks()
        (HERE/"lift-checks.json").write_text(json.dumps(out,indent=2)+"\n")
    else:
        out=recover(args.n,1<<(args.bits or threshold(args.n)),args.residue)
    print(json.dumps(out,indent=2))
