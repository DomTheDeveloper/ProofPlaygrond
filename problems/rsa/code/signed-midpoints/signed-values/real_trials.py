"""Evaluate real imprimitive Dirichlet L signals from public toy products.

The theta sum uses only the nonunit flag at each scanned position. It never
uses a factor as a numerical Fourier coefficient. The full-period log-gamma
test supplies a separate direct evaluation of the simple-zero derivative.
"""
from fractions import Fraction
from functools import lru_cache
from math import ceil, gcd, isqrt, log2
from pathlib import Path
import json
import subprocess
import tempfile
from time import perf_counter
import mpmath as mp
import numpy as np
from scipy.special import gammaln
from characters import at_zero, character_table, separator

ROOT=Path(__file__).resolve().parent
DATA=ROOT/"data"


@lru_cache(maxsize=64)
def h_weight(j):
    """(1 * (id times mu))(j) = product of 1-ell over distinct primes ell|j."""
    result=1
    for d in range(2,j+1):
        if j%d==0:
            result*=1-d
            while j%d==0:
                j//=d
    return result


def chi4(n):
    return (1 if n%4==1 else -1) if n%2 else 0


def period_gamma(n):
    d=separator(n); table=np.array(character_table(d),dtype=np.int8)
    period=abs(d)*n
    c=at_zero(d);total=np.longdouble(0);start=perf_counter()
    for begin in range(1,period+1,300000):
        x=np.arange(begin,min(period+1,begin+300000),dtype=np.int64)
        chi=table[x%abs(d)]*(np.gcd(x,n)==1)
        mask=chi!=0
        total+=np.sum(chi[mask]*gammaln(x[mask].astype(float)/period),dtype=np.longdouble)
    slope=mp.mpf(str(total));factor=int(mp.nint(mp.exp(slope*c.denominator/(2*c.numerator))))
    if not (1<factor<n and n%factor==0):
        raise ArithmeticError("direct derivative did not yield an integer divisor")
    return {"period":period,"discriminant":d,"slope":str(total),"selected_factor":str(factor),
            "verified_other_factor":str(n//factor),"wall_seconds":perf_counter()-start}


@lru_cache(maxsize=8)
def beta(s):
    return mp.dirichlet(s,[0,1,0,-1])


def beta_tail(s,n):
    """Short-frequency term of the primitive split; the remainder is tiny here."""
    alpha=(s+1)/2
    return sum(chi4(j)*mp.power(j,-s)*mp.gammainc(alpha,mp.pi*n*j*j/4,mp.inf,regularized=True)
               for j in (1,3,5))


def decode_sum(n,z,u,levels):
    eta=chi4(n);w=eta*u
    for j in range(levels):
        z=z*z-2*w
        if j+1<levels:
            w=w*w
    s=int(mp.nint(z));disc=s*s-4*n
    if disc<0:
        raise ArithmeticError("negative discriminant")
    root=isqrt(disc);p=(s+root)//2;q=(s-root)//2
    if p*q!=n or not (1<q<p):
        raise ArithmeticError("direct theta sum did not recover a verified product")
    return p,q,float(abs(s-z))


def theta_read(n,unit_positions,cutoff,levels):
    s=mp.mpf(1)/(1<<levels);a=(1+s)/2;b=1-s/2
    eta=chi4(n);u=mp.power(n,s)
    constant=mp.power(4/mp.pi,mp.mpf(".5")-s)*mp.gamma(b)/mp.gamma(a)
    pi_period=mp.pi/(4*n)
    first=[];dual=[]
    @lru_cache(maxsize=None)
    def weight_b(index):
        return mp.gammainc(b,pi_period*index*index,mp.inf,regularized=True)
    for e in unit_positions:
        sign=chi4(e)
        first.append(sign*mp.power(e,-s)*mp.gammainc(a,pi_period*e*e,mp.inf,regularized=True))
        inner=mp.fsum(chi4(j)*h_weight(j)*mp.power(j,s-1)*weight_b(j*e)
                      for j in range(1,1+cutoff//e,2))
        dual.append(sign*mp.power(e,s)*inner)
    delta=mp.fsum(first)+eta*constant/u*mp.fsum(dual)
    delta+=constant*beta_tail(1-s,n)+eta/u*beta_tail(s,n)
    z=u*delta/beta(s)
    p,q,error=decode_sum(n,z,u,levels)
    raw=beta(s)*(1+eta/u)-delta
    return {"s":f"1/{1<<levels}","unamplified_L":mp.nstr(raw,42),"p":str(p),"q":str(q),
            "sum_rounding_error":error}


def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("mode",choices=["theta","gamma","grid","window"])
    parser.add_argument("--resume",action="store_true",help="reuse completed cases already recorded in the output")
    args=parser.parse_args();mp.mp.dps=88
    cases=json.loads((DATA/"small-inputs.json").read_text())
    cases={"example-35":"35","example-143":"143","example-1073":"1073","example-1591":"1591",**cases}
    target=DATA/(args.mode+"-blind.json")
    out=json.loads(target.read_text()) if args.resume and target.exists() else {}
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/"unit-flags"
        if args.mode=="theta":
            subprocess.run(["g++","-O3","-std=c++17",str(ROOT/"unit_flags.cpp"),"-o",str(exe)],check=True)
        if args.mode=="grid":
            subprocess.run(["g++","-O3","-std=c++17",str(ROOT/"block_flags.cpp"),
                            "-lgmpxx","-lgmp","-o",str(exe)],check=True)
        if args.mode=="window":
            box_exe=Path(td)/"window-reader"
            for source,binary in [("window_reader.cpp",box_exe),("window_flags.cpp",exe)]:
                subprocess.run(["g++","-O3","-std=c++17",str(ROOT/source),"-lgmpxx","-lgmp","-o",str(binary)],check=True)
        for key,raw in cases.items():
            if key in out:continue
            n=int(raw)
            if args.mode=="gamma":
                if abs(separator(n))*n>85000000:
                    continue
                out[key]=period_gamma(n)
            else:
                if n<1000: continue
                t=perf_counter()
                bits=n.bit_length()
                if args.mode=="grid" and not 40<=bits<=72:continue
                if args.mode=="window" and bits<52:continue
                if args.mode=="theta" and bits>52:continue
                k=(bits+1)//2
                target_bits=max(k+26, (3*k+1)//2+6)+10
                cutoff=int(mp.ceil(mp.sqrt(4*n*target_bits*mp.log(2)/mp.pi)))
                if cutoff>=n:continue
                # All synthetic factors have the same bit width, except the two
                # named examples. A universal start of 1 works for both.
                first=1
                if args.mode=="theta":
                    run=subprocess.run([exe],input=f"{n} {first} {cutoff}\n",text=True,capture_output=True,check=True)
                    grid={}
                elif args.mode=="grid":
                    degree=524288 if bits>=80 else 262144
                    run=subprocess.run([exe,str(degree)],input=f"{n} {cutoff}\n",text=True,capture_output=True,check=True)
                    block,num_blocks=map(int,run.stderr.split())
                    grid={"block_degree":block,"number_of_blocks":num_blocks}
                else:
                    base=[box_exe,"131072","95000000"]
                    box=json.loads(subprocess.run(base,input=f"{n}\n",text=True,capture_output=True,check=True).stdout)
                    lo,hi=int(box["low"]),int(box["high"])
                    if hi-lo>262143:
                        smaller=subprocess.run(base+["subinterval"],input=f"{n} {lo} {hi}\n",text=True,capture_output=True,check=True)
                        region=json.loads(smaller.stdout);lo,hi=int(region["low"]),int(region["high"])
                    run=subprocess.run([exe],input=f"{n} {cutoff} {lo} {hi}\n",text=True,capture_output=True,check=True)
                    grid={"initial_candidate_positions":int(box["high"])-int(box["low"])+1,
                          "factor_bracket_positions":hi-lo+1,"candidate_flags_checked":int(run.stderr),
                          "block_degree":box["block_size"],"number_of_blocks":box["available_blocks"]}
                positions=[int(x) for x in run.stdout.split()]
                if cutoff<=1000000:
                    assert positions==[i for i in range(1,cutoff+1,2) if gcd(i,n)>1]
                flags_seconds=perf_counter()-t
                values=[theta_read(n,positions,cutoff,l) for l in (1,10)]
                out[key]={"last_index":cutoff,"odd_indices_scanned":(cutoff+1)//2,"nonunit_flags":len(positions),
                          "scan_seconds":flags_seconds,"wall_seconds":perf_counter()-t,"values":values,**grid}
            print(args.mode,key,"verified",flush=True)
            target.write_text(json.dumps(out,indent=2)+"\n")


if __name__=="__main__":
    main()
