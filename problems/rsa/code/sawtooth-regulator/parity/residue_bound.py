"""Produce and independently check a global exclusion for a weighted factor difference modulo 2**j."""
import argparse
import json
import sys
from math import comb, gcd, isqrt
from pathlib import Path

from blind_lines import root_odd

HERE=Path(__file__).resolve().parent
if hasattr(sys,"set_int_max_str_digits"):
    sys.set_int_max_str_digits(100000)


def odd_roots(n,u,v,j):
    kk=1<<(j-1)
    t=(v*n*pow(u,-1,2*kk))%(2*kk)
    r=root_odd(t,j)
    assert t%8==1 and (r*r-t)%(2*kk)==0
    return sorted((r%kk,-r%kk))


def parameters(n,u,v,j):
    if gcd(u*v,2*n)!=1:
        raise ValueError("Odd slopes coprime to the modulus required")
    k=1<<(j-1)
    for t in odd_roots(n,u,v,j):
        lo=-((t-isqrt(n)-1)//k)
        hi=((1<<1024)-1-t)//k
        x0=(lo+hi)//2
        delta=max(x0-lo,hi-x0)
        middle=(t*pow(k,-1,n)+x0)%n
        yield t,middle,delta


def no_root(rows,ell):
    for x in range(ell):
        for row in rows:
            val=0
            for c in reversed(row):
                val=(val*x+c)%ell
            if val:
                break
        else:
            return False
    return True


def validate(n,u,v,j,receipts):
    params=list(parameters(n,u,v,j))
    assert len(receipts)==len(params)==2
    for (residue,mid,rad),cert in zip(params,receipts):
        assert (cert["residue"],cert["shift"],cert["radius"])==(residue,mid,rad)
        e=cert["exponent"]
        assert 1<=e<=100
        rows=cert["rows"]
        for row in rows:
            assert sum(abs(c)*rad**i for i,c in enumerate(row))**2 < n**e
            for j0 in range(e):
                val=sum(comb(i,j0)*(-mid)**(i-j0)*row[i] for i in range(j0,len(row)))
                assert val%(n**(e-j0))==0
        ell=cert["test_modulus"]
        assert ell>1 and no_root(rows,ell)
    return True


def produce(n,rad,mid,e):
    from flint import fmpz_mat
    dim=2*e+1
    basis=[]
    for i in range(dim):
        power=min(i,e)
        shift=i-power
        row=[0]*dim
        for j0 in range(power+1):
            col=j0+shift
            row[col]=n**(e-power)*comb(power,j0)*mid**(power-j0)*rad**col
        basis.append(row)
    reduced=fmpz_mat(basis).lll()
    polys=[]
    for i in range(dim):
        raw=[int(reduced[i,j0]) for j0 in range(dim)]
        if sum(abs(c) for c in raw)**2>=n**e:
            continue
        row=[c//rad**j0 for j0,c in enumerate(raw)]
        assert all(c*rad**j0==raw[j0] for j0,c in enumerate(row))
        polys.append(row)
        for ell in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127):
            if no_root(polys,ell):
                return polys,ell
    return None


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--j",type=int,default=551)
    parser.add_argument("--make",action="store_true")
    args=parser.parse_args()
    n=int(json.loads((HERE/"number-15.json").read_text())["n"])
    u,v=7505,8963
    dest=HERE/f"residue-{args.j}.json"
    if args.make:
        receipts=[]
        for residue,mid,rad in parameters(n,u,v,args.j):
            for e in (7,9,11,13,16,20,24):
                result=produce(n,rad,mid,e)
                if result:
                    break
            if result is None:
                raise RuntimeError("Insufficient lattice dimension")
            polys,ell=result
            cert=dict(residue=residue,shift=mid,radius=rad,exponent=e,test_modulus=ell,rows=polys)
            receipts.append(cert)
            print("residue",str(residue)[:18],"radius bits",rad.bit_length(),"exponent",e,"modulus",ell,flush=True)
        validate(n,u,v,args.j,receipts)
        dest.write_text(json.dumps(dict(u=u,v=v,j=args.j,certificates=receipts),indent=2)+"\n")
    else:
        data=json.loads(dest.read_text())
        assert (data["u"],data["v"],data["j"])==(u,v,args.j)
        print(validate(n,u,v,args.j,data["certificates"]))
