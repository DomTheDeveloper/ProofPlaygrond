"""Infer a splitting quadratic from triples of public products using dyadic rational reconstruction."""
import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter

HERE=Path(__file__).resolve().parent


def val2(x):
    if x==0:
        raise ValueError("2-adic valuation of zero")
    return (x & -x).bit_length()-1


def reconstruct(residue,bits):
    modulus=1<<bits
    cap=isqrt((modulus-1)//2)
    a,b=modulus,residue%modulus
    x,y=0,1
    while b>cap:
        q,r=divmod(a,b)
        a,b=b,r
        x,y=y,x-q*y
    if not y or abs(y)>cap or gcd(b,y)!=1 or (residue*y-b)%modulus:
        return None
    return (b,y) if y>0 else (-b,-y)


def fit(d1,d2,h1,h2):
    if not h1 or not h2 or h1==h2:
        return None
    slope1, slope2=Fraction(d1,h1),Fraction(d2,h2)
    a=(slope2-slope1)/(h2-h1)
    b=slope1-a*h1
    if not a or a.denominator!=1 or b.denominator!=1:
        return None
    return int(a),int(b)


def index_roots(a,b,c,value):
    D=b*b+4*a*(value-c)
    if D<0:
        return []
    s=isqrt(D)
    if s*s!=D:
        return []
    return sorted({Fraction(-b+z,2*a) for z in (s,-s)})


def split_at(n,root,a,b,disc_sqrt):
    # At an integral recovery coordinate one of b+2ar +/- sqrt(discriminant)
    # is a multiple of each genuine linear factor of n.
    v=2*a*root+b
    for s in (disc_sqrt,-disc_sqrt):
        x=v+s
        fac=gcd(x.numerator,n)
        if 1<fac<n and n%fac==0:
            return (max(fac,n//fac),min(fac,n//fac))
    return None


def infer(triple,scales):
    base,first,second=sorted(triple,key=lambda row:row["n"])
    c=base["n"]
    if val2(first["n"]-c)>val2(second["n"]-c):
        first,second=second,first
    d1,d2=first["n"]-c,second["n"]-c
    shift=min(val2(d1),val2(d2))
    odd=d1>>shift
    maximum=max(scales)
    ratio=((d2>>shift)*pow(odd,-1,1<<maximum))%(1<<maximum)
    tried=set()
    for k in scales:
        point=reconstruct(ratio,k)
        if point is None or point in tried:
            continue
        tried.add(point)
        h2,h1=point
        coeffs=fit(d1,d2,h1,h2)
        if coeffs is None:
            continue
        a,b=coeffs
        disc=b*b-4*a*c
        if disc<=0:
            continue
        r=isqrt(disc)
        if r*r!=disc:
            continue
        ids=[base["id"],first["id"],second["id"]]
        points=[0,h1,h2]
        rec=[]
        for row,t in zip((base,first,second),points):
            assert a*t*t+b*t+c==row["n"]
            pp=split_at(row["n"],Fraction(t),a,b,r)
            if pp is None:
                break
            rec.append(dict(id=row["id"],p=pp[0],q=pp[1],t=t))
        if len(rec)==3:
            return dict(anchors=ids,coordinates=points,removed_power=shift,
                        reconstruction_bits=k,a=a,b=b,c=c,disc_sqrt=r,recovered=rec)
    return None


def square_obstruction(a,b,c,n):
    E=b*b+4*a*(n-c)
    if E<0:return dict(kind="negative")
    for p in range(3,1000,2):
        if all(p%d for d in range(3,isqrt(p)+1,2)) and pow(E,(p-1)//2,p)==p-1:
            return dict(kind="quadratic_nonresidue",prime=p,residue=E%p)
    return dict(kind="integer_square_test",root=isqrt(E),square=(isqrt(E)**2==E))


def scan(rows,scales):
    start=perf_counter()
    results=[]
    for tri in combinations(rows,3):
        result=infer(tri,scales)
        if result:
            a,b,c=(result[i] for i in ("a","b","c"))
            members={}
            for row in rows:
                roots=index_roots(a,b,c,row["n"])
                if roots:
                    entries=[]
                    for t in roots:
                        entry=split_at(row["n"],t,a,b,result["disc_sqrt"])
                        if entry:
                            entries.append(dict(t=str(t),p=entry[0],q=entry[1]))
                    if entries:members[row["id"]]=entries
            result["all_members"]=members
            results.append(result)
    ids=sorted({i for r in results for i in r["all_members"]})
    return dict(inputs=len(rows),triples=len(list(combinations(rows,3))),
                scales=list(scales),relations=results,recovered_ids=ids,seconds=round(perf_counter()-start,6))


def checks():
    count=0
    for k in range(3,14):
        m=1<<k
        cap=isqrt((m-1)//2)
        for v in range(1,cap+1,2):
            for u in range(-cap,cap+1):
                if gcd(u,v)!=1:continue
                assert reconstruct(u*pow(v,-1,m),k)==(u,v)
                count+=1
    print(count,"admissible fractions recovered exactly")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--test",action="store_true")
    ap.add_argument("--input",type=Path,default=HERE/"inputs.json")
    ap.add_argument("--output",type=Path,default=HERE/"affine-results.json")
    args=ap.parse_args()
    if args.test:
        checks()
    else:
        rows=json.loads(args.input.read_text())
        data=scan(rows,(8,16,32,64,128,256,512,1024,2048))
        target=int(json.loads((HERE/"number-15.json").read_text())["n"])
        for r in data["relations"]:
            r["target_membership"]=square_obstruction(r["a"],r["b"],r["c"],target)
        args.output.write_text(json.dumps(data,indent=2)+"\n")
        print(data["inputs"],data["triples"],len(data["relations"]),data["recovered_ids"],data["seconds"])
        for r in data["relations"]:
            print(r["coordinates"],r["removed_power"],r["reconstruction_bits"],r["target_membership"])
