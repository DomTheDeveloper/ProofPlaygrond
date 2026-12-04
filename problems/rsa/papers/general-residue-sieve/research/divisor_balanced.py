"""Balanced Proth fixtures and public arithmetic budgets for the complete divisor sieve."""
import argparse
import json
from pathlib import Path
from time import perf_counter
from flint import fmpz
from divisor_lattice import prime, solve, success_rate

ODD = [r for r in range(3,98) if prime(r)]


def axes(bits):
    f={2:(bits+1)//2}
    for r in ODD:
        v=0; product=1
        while product*r<=65536:
            product*=r; v+=1
        f[r]=v
    return f


def bounded_coefficients():
    for k in range(16385,32768,2):
        m=k
        for r in ODD:
            while m%r==0:
                m//=r
        if m==1:
            yield k


def make_pair(factor_bits):
    tested=0
    coeff=list(bounded_coefficients())
    for h in range(factor_bits-15, factor_bits-25,-1):
        found=[]
        for k in coeff:
            p=(k<<h)+1
            tested+=1
            if not fmpz(p).is_probable_prime():
                continue
            witness=next((a for a in range(2,100) if pow(fmpz(a),(p-1)//2,fmpz(p))==p-1),None)
            if witness is None: continue
            assert k < (1<<h)
            found.append((p,dict(k=k,h=h,witness=witness)))
            if len(found)==2:
                assert found[1][0]<2*found[0][0]
                return found,tested
    raise ValueError("fixture budget exhausted")


def execute(n):
    f=axes(n.bit_length()); ts=perf_counter(); answers=[]
    for a in (2,3,5,7):
        out=solve(n,a,f)
        row={}
        for k,v in out.items():
            row[k]=hex(v) if isinstance(v,int) and v.bit_length()>64 else v
        answers.append(dict(base=a,**row))
    return answers,perf_counter()-ts


def run(widths):
    rows=[]
    for bits in widths:
        start=perf_counter()
        found,tested=make_pair(bits); prep=perf_counter()-start
        [(p,pc),(q,qc)]=found
        n=p*q
        answers,elapsed=execute(n)
        assert all(w["status"]!="split_terminal" for w in answers)
        for w in answers:
            if "factor" in w:
                assert int(w["factor"],16) in (p,q)
        rate=success_rate(p,q,axes(n.bit_length()))
        rows.append(dict(product_bits=n.bit_length(),N_hex=hex(n),certificates=[pc,qc],
                         construction_seconds=prep,candidates=tested,solve_4bases_seconds=elapsed,
                         probability_fraction_hex=[hex(rate.numerator),hex(rate.denominator)],
                         rows=answers))
    return rows


def controls(path):
    rows=[]
    for i,record in enumerate(json.loads(Path(path).read_text())):
        n=int(record["N"],16)
        ans,elapsed=execute(n)
        p,q=sorted(int(x,16) for x in record["labels"])
        assert n==p*q
        from math import gcd,prod
        L=prod(r**v for r,v in axes(n.bit_length()).items())
        rows.append(dict(control=i,bits=n.bit_length(),seconds=elapsed,
                         uncovered_cofactor_bits=[((p-1)//gcd(L,p-1)).bit_length(),
                                                  ((q-1)//gcd(L,q-1)).bit_length()],
                         rows=ans))
    return rows


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--widths",type=int,nargs="+",default=[256,512,1024,2048])
    ap.add_argument("--controls",help="JSON array with N in hex and post-run labels")
    args=ap.parse_args()
    print(json.dumps(controls(args.controls) if args.controls else run(args.widths),indent=2))
