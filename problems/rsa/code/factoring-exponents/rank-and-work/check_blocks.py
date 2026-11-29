"""Reproducible deterministic block-factor benchmarks and independent validation."""
import argparse
import hashlib
import json
from math import gcd,isqrt
from pathlib import Path
import shutil
import statistics
import subprocess
import time
from sympy import isprime, nextprime
from close_case import build as balanced_short_gap, weighted as balanced_weighted_gap

here=Path(__file__).resolve().parent


def digest(label):
    return int.from_bytes(hashlib.sha256(label.encode()).digest(),"big")


def test_prime(bits, tag):
    low=3<<(bits-2)
    p=int(nextprime(low+digest(tag)%(2**(bits-2)-512)))
    assert p.bit_length()==bits and isprime(p)
    return p


def proth_case():
    p=test_prime(31,"semiprime-block/short")
    for k in range(3*2**15+1,2**17,2):
        q=(k<<2000)+1
        if not isprime(q):
            continue
        for a in range(2,128):
            if pow(a,(q-1)//2,q)==q-1:
                assert k<2**2000 and (p*q).bit_length()==2048
                return p,q,{"k":k,"e":2000,"a":a}
    raise AssertionError("no certified test prime")


def timed(args):
    start=time.perf_counter()
    output=subprocess.check_output(list(map(str,args)),text=True)
    return output,time.perf_counter()-start


def run(binary, fast=False, save_path=None, resume=False):
    digest_binary=hashlib.sha256(binary.read_bytes()).hexdigest()
    saved={}
    if resume and save_path and save_path.is_file():
        saved={row["n"]:row for row in json.loads(save_path.read_text())}
    tiny=[*range(2,2049),5141,32761,1009**2,7**7,19*23*29*31]
    for options in ([],["--blocks"]):
        out,_=timed([binary,*options,*tiny])
        for N,line in zip(tiny,out.splitlines(),strict=True):
            n,p,q=map(int,line.split()[:3])
            assert n==N==p*q
            assert (p==1)==bool(isprime(N))
    print(f"All {len(tiny)} small/edge inputs returned a valid split or the correct prime result.",flush=True)
    rows=[]
    for bits, reps in ((40,5),(48,5),(56,5),(64,7),(72,7),(80,5),(88,3),(96,3),(104,3),(112,3),(120,1)):
        if fast and bits>64: break
        for j in range(reps):
            p,q=sorted(test_prime(bits//2,f"semiprime/heldoutB/{bits}/{j}/{side}") for side in ("a","b"))
            assert p<q and (p*q).bit_length()==bits
            rows.append((bits,p,q,None))
    if not fast:
        p,q,cert=proth_case()
        rows.append((2048,p,q,cert))
        for make_case in (balanced_short_gap,balanced_weighted_gap):
            p,q,cert=make_case()
            rows.append((2048,p,q,cert))
    results=[]
    for bits,p,q,cert in rows:
        n=p*q
        if str(n) in saved:
            row=saved[str(n)]
            assert row["solver_sha256"]==digest_binary and (int(row["p"]),int(row["q"]))==(p,q)
            results.append(row)
            continue
        kind="balanced" if cert is None else (
                "weighted_gap" if "weighted_multiplier" in cert else
                "short_gap" if "k1" in cert else "small_factor")
        wall=secs=rounds=degree=max_index=None
        if bits<=80 or kind=="small_factor":
            out,wall=timed([binary,"--blocks",n])
            N,d,e,nr,deg,mi,sec=out.split()[:7]
            rounds,degree,max_index,secs=int(nr),int(deg),int(mi),float(sec)
            assert (int(N),int(d),int(e))==(n,p,q)
        hybrid,hw=timed([binary,n])
        hn,hd,he,hr,hdeg,hi,hs,hsteps,restarts,path,gs,mult,winning=hybrid.split()
        assert (int(hn),int(hd),int(he))==(n,p,q)
        direct_gap=None
        if kind in ("short_gap","weighted_gap"):
            k=cert.get("weighted_multiplier",1)
            assert int(winning)==cert["predicted_gap_tests"] and path=="gap" and int(mult)==k
            tick=time.perf_counter()
            rad=4*k*n
            x=isqrt(rad)
            if x*x<rad: x+=1
            if (x%2==1)!=(k%2==0): x+=1
            for i in range(1,cert["predicted_gap_tests"]+1):
                delta=x*x-rad
                t=isqrt(delta)
                if t*t==delta:
                    d=gcd((x-t)//2,n)
                    if 1<d<n:
                        assert sorted((d,n//d))==[p,q] and i==cert["predicted_gap_tests"]
                        break
                x+=2
            else:
                raise AssertionError("direct gap reference did not recover the factors")
            direct_gap=time.perf_counter()-tick
        reference=None
        if kind in ("balanced","small_factor") and shutil.which("factor"):
            out,reference=timed(["factor",n])
            assert sorted(map(int,out.split(":")[1].split()))==[p,q]
        results.append(dict(bits=bits,kind=kind,solver_sha256=digest_binary,n=str(n),p=str(p),q=str(q),certificate=cert,
                            shifts=rounds,max_degree=degree,max_index=max_index,
                            solver_seconds=secs,wall_seconds=wall,hybrid_seconds=float(hs),hybrid_wall_seconds=hw,
                            hybrid_steps=int(hsteps),hybrid_shifts=int(hr),hybrid_path=path,
                            hybrid_restarts=int(restarts),gap_checks=int(gs),winning_multiplier=int(mult),winning_checks=int(winning),direct_gap_seconds=direct_gap,gnu_seconds=reference))
        if save_path:
            temporary=save_path.with_suffix(".tmp")
            temporary.write_text(json.dumps(results,indent=2)+"\n")
            temporary.replace(save_path)
        print(f"{bits:4} bits {kind}, factors {p.bit_length()}+{q.bit_length()} bits, blocks {secs}, hybrid {float(hs):.6f}s, GNU {reference}, successful path {path}",flush=True)
    for bits,kind in dict.fromkeys((x["bits"],x["kind"]) for x in results):
        group=[x for x in results if (x["bits"],x["kind"])==(bits,kind)]
        med=lambda k: round(statistics.median(x[k] for x in group),6) if group[0][k] is not None else None
        print(bits,kind,len(group),med("solver_seconds"),med("hybrid_seconds"),med("wall_seconds"),med("hybrid_wall_seconds"),
              med("gnu_seconds") if group[0]["gnu_seconds"] else None,flush=True)
    return results

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",type=Path,default=here/"block_factor")
    ap.add_argument("--fast",action="store_true")
    ap.add_argument("--json",type=Path)
    ap.add_argument("--resume",action="store_true")
    args=ap.parse_args()
    rows=run(args.binary.resolve(),args.fast,args.json,args.resume)
    if args.json:
        args.json.write_text(json.dumps(rows,indent=2)+"\n")
