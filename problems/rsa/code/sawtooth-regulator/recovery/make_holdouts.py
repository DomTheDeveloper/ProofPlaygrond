"""Generate reproducible research controls. The solvers read only opaque identifiers and products."""
from hashlib import sha256,shake_256
import json
from math import gcd,isqrt
from pathlib import Path
from flint import fmpz

HERE=Path(__file__).resolve().parent
B=1<<1024


def number(tag,bits):
    return int.from_bytes(shake_256(("sawtooth-independent-v1|"+tag).encode()).digest((bits+7)//8),"big")% (1<<bits)


def base(tag,large,residue):
    low,high=((90,96) if large else (73,83))
    x=B*low//100+number(tag,1024)%(B*(high-low)//100)
    return x+(residue-x)%24


def prime(x):
    while not fmpz(x).is_probable_prime():
        x+=24
    return x


def identifier(n):
    return sha256(str(n).encode("ascii")).hexdigest()[:14]


def make():
    controls=[]
    for i in range(4):
        p=prime(base(f"independent-p-{i}",True,13))
        q=prime(base(f"independent-q-{i}",False,23))
        controls.append(dict(kind="independent",p=p,q=q))
    scale=1<<760
    t0=base("affine-p-origin",True,13)
    t1=base("affine-q-origin",False,23)
    c0=number("affine-p-step",40)|1
    c1=number("affine-q-step",43)|1
    while gcd(c0,t0)>1:c0+=2
    while gcd(c1,t1)>1:c1+=2
    u,v=3*c0*scale,3*c1*scale
    primes=[x for x in range(2,1800) if all(x%d for d in range(2,isqrt(x)+1))]
    forbidden=[]
    for l in primes:
        for a,b in ((t0,u),(t1,v)):
            if b%l:forbidden.append((l,-a*pow(b,-1,l)%l))
            else:assert a%l
    candidates=[]
    for first in range(0,1<<25,65536):
        ok=bytearray(b"\x01")*65536
        for l,r in forbidden:
            at=(r-first)%l
            ok[at::l]=bytes((65535-at)//l+1)
        i=ok.find(1)
        while i>=0:
            t=first+i
            p,q=t0+t*u,t1+t*v
            if fmpz(p).is_probable_prime() and fmpz(q).is_probable_prime():
                candidates.append(dict(kind="fresh-affine",p=p,q=q))
                if len(candidates)==4:break
            i=ok.find(1,i+1)
        if len(candidates)==4:break
    assert len(candidates)==4
    controls.extend(candidates)
    public=[]
    for row in controls:
        p,q=row["p"],row["q"]
        row["n"]=p*q
        row["id"]=identifier(p*q)
        assert p>q and p.bit_length()==q.bit_length()==1024 and (p*q).bit_length()==2048 and p*q%24==11
        public.append(dict(id=row["id"],n=p*q))
    public.sort(key=lambda r:r["id"])
    (HERE/"holdouts.json").write_text(json.dumps(public,indent=2)+"\n")
    (HERE/"holdout-reference.json").write_text(json.dumps(controls,indent=2)+"\n")
    original=json.loads((HERE/"inputs.json").read_text())
    mixed=sorted(original+public,key=lambda r:r["id"])
    (HERE/"mixed-inputs.json").write_text(json.dumps(mixed,indent=2)+"\n")


if __name__=="__main__":
    make()
