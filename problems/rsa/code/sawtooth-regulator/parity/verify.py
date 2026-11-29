"""Verify branch paths, prime ranks, neighboring tips, low characters, and portable ECPP chains."""
import argparse
import itertools
import json
from functools import cache
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT/(name+".json")).read_text())


def log_series(y):
    """For 1 <= y <= 2, enclose log(y) by positive rational series and a geometric tail."""
    z=(y-1)/(y+1)
    assert 0<=z<=Fraction(1,3)
    terms=7
    lower=sum(2*z**(2*j+1)/(2*j+1) for j in range(terms))
    remainder=2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return lower,lower+remainder


@cache
def count_bounds(x):
    """Integer outward bounds from Rosser and Schoenfeld, Theorem 1 (1962)."""
    k=x.bit_length()-1
    l2,h2=log_series(Fraction(2))
    lm,hm=log_series(Fraction(x,1<<k))
    ll,lh=k*l2+lm,k*h2+hm
    lower=x*(2*lh+1)/(2*lh*lh)
    upper=x*(2*ll+3)/(2*ll*ll)
    return lower.numerator//lower.denominator+1,(upper.numerator-1)//upper.denominator


def rank_path(n,p,depth):
    a=count_bounds(isqrt(n))
    a=tuple(v+1 for v in a)
    b=count_bounds((1<<1024)-1)
    p_lo,p_hi=count_bounds(p)
    path=""
    for _ in range(depth):
        m=tuple((a[i]+b[i])//2 for i in (0,1))
        if p_hi<=m[0]:
            b=m
            path+="L"
        elif p_lo>m[1]:
            a=tuple(v+1 for v in m)
            path+="R"
        else:
            raise AssertionError("Explicit prime counts overlap this split")
    return path


def int_path(n,p,depth):
    a,b=isqrt(n)+1,(1<<1024)-1
    path=""
    for _ in range(depth):
        m=(a+b)//2
        if p<=m:
            path+="L"
            b=m
        else:
            path+="R"
            a=m+1
    return path


def chi(n,x):
    if x%2==0:
        return 0
    a=(4*n)%x
    sign=1
    while a:
        while a%2==0:
            a//=2
            if x%8 in (3,5):
                sign=-sign
        a,x=x,a
        if a%4==x%4==3:
            sign=-sign
        a%=x
    return sign if x==1 else 0


def prime_proofs(label, numbers):
    from cypari import pari
    proofs=read("certificates/"+label)
    assert set(proofs)==set(numbers)
    for name,p in numbers.items():
        proof=proofs[name]
        assert (proof if isinstance(proof,int) else proof[0][0])==p
        assert int(pari(str(proof)).primecertisvalid())==1


def common_bits(nums,bits,low):
    x=0
    for n in nums[1:]:
        x |= n^nums[0]
    if not x:
        return bits
    return (x&-x).bit_length()-1 if low else bits-x.bit_length()


def verify(certify=True):
    n=int(read("number-15")["n"])
    s,h=isqrt(n),isqrt(2*n)
    U=(1<<1024)-1
    if certify:
        from cypari import pari
        pari.allocatemem(128<<20,1<<30,silent=True)
    tips=read("tips")
    t=tips["primes"]
    if certify:
        prime_proofs("tips",t)
    a,b,c=(t[k] for k in "abc")
    checked=set()
    for offset,kind,w in tips["witnesses"]:
        x=s+offset
        assert a<x<c and x%2==1 and x!=b and x not in checked
        if kind=="divisor":
            assert 1<w<x and x%w==0
        else:
            assert kind=="Fermat" and 1<w<x and pow(w,x-1,x)!=1
        checked.add(x)
    assert checked == set(range(a+2,c,2))-{b}
    rows=[]
    mismatches={}
    for letters in itertools.product("LR",repeat=4):
        label="".join(letters)
        row=read("case-"+label)
        p,q,n1=(row[k] for k in ("p","q","n"))
        assert p*q==n1>n and gcd(n,n1)==1
        assert p>q and p.bit_length()==q.bit_length()==1024
        assert isqrt(n1)==s and isqrt(2*n1)==h
        assert a*b<n<n1<b*c
        assert int_path(n1,p,4)==rank_path(n1,p,4)==label
        # Exactly one multiple of p and of q in h!, and only q contributes in s!.
        assert q<=s<p<=h<2*q and h-s<q
        assert row["u"]*p==row["A"]+row["B"] and row["v"]*q==row["A"]-row["B"]
        assert chi(n1,1)==1 and all(chi(n1,i)==chi(n,i) for i in range(1,37))
        mismatches[label]=next(i for i in range(37,1000) if chi(n1,i)!=chi(n,i))
        assert (p%24,q%24)==(13,23)
        if certify:
            prime_proofs(label,{"p":p,"q":q})
        rows.append(row)
    ns=[n]+[r["n"] for r in rows]
    pp=[r["p"] for r in rows]
    qq=[r["q"] for r in rows]
    assert all(p%15015==pp[0]%15015 for p in pp)
    assert all(q%15015==qq[0]%15015 for q in qq)
    assert common_bits(ns,2048,False)>=1028 and common_bits(ns,2048,True)>=448
    assert min(common_bits(pp,1024,True),common_bits(qq,1024,True))>=16
    meta=read("line")
    u,v,A,D,k,z=(meta[i] for i in ("u","v","A","D","k","s"))
    m=(s+1+U)//2
    assert D==A*A-u*v*n and D>0 and isqrt(D)**2<D and (D&-D)==1<<(2*z)
    assert (D>>(2*z))%8==1 and (u*m-A)**2<D
    assert u*(s+1)<A-isqrt(D)-1 and A+isqrt(D)+1<u*U
    ns2=[n]
    ps2=[]
    qs2=[]
    scans=read("line-search")
    for side,error in itertools.product("LR",("above","below")):
        label="line-"+side+"-"+error
        row=read("case-"+label)
        n1,p,q,B=(row[i] for i in ("n","p","q","B"))
        assert p*q==n1 and gcd(n,n1)==1 and p>q and p.bit_length()==q.bit_length()==1024
        assert A+B==u*p and A-B==v*q and B*B==A*A-u*v*n1
        assert (n1>n)==(error=="above") and int_path(n1,p,1)==side
        assert (p<=m)==(side=="L")
        found=scans[label]["answer"]
        assert found and (found["p"],found["q"],found["side"])==(p,q,side)
        if certify:
            prime_proofs(label,{"p":p,"q":q})
        ns2.append(n1)
        ps2.append(p)
        qs2.append(q)
    assert min(common_bits(ps2,1024,True),common_bits(qs2,1024,True))>=k-z-1
    assert common_bits(ns2,2048,True)>=1472 and common_bits(ns2,2048,False)>=32
    assert len(set(pp+qq+ps2+qs2))==40
    no=scans["number-15"]
    assert no["answer"] is None and no["ordinary_squares"]==0
    odds_left=(m+1)//2-(s+1)//2
    odds_right=(U+1)//2-(m+1)//2
    return dict(matched_paths=len(rows),prime_rank_paths_verified=len(rows),
                tip_prime_offsets=[a-s,b-s,c-s],certified_intervening_odd_composites=len(checked),
                common_top=common_bits(ns,2048,False),common_bottom=common_bits(ns,2048,True),
                common_p_suffix=common_bits(pp,1024,True),common_q_suffix=common_bits(qq,1024,True),
                first_differing_character_argument=mismatches,
                line_common_top=common_bits(ns2,2048,False),line_common_bottom=common_bits(ns2,2048,True),
                line_p_suffix=common_bits(ps2,1024,True),line_q_suffix=common_bits(qs2,1024,True),
                v2_D=2*z,line_examples=len(ps2),primality_certificates_verified=43 if certify else 0,
                target_left_odd_count=odds_left,target_right_odd_count=odds_right,
                target_left_odd_parity=odds_left%2,target_right_odd_parity=odds_right%2)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-ecpp",action="store_true")
    parser.add_argument("--save",action="store_true")
    args=parser.parse_args()
    result=verify(not args.skip_ecpp)
    contents=json.dumps(result,indent=2)+"\n"
    if args.save:
        (ROOT/"verification.json").write_text(contents)
    print(contents,end="")
