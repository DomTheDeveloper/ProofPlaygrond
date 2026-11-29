"""Audit finite coefficient precision against the integer half-sum in the two study cohorts.

The generator deliberately uses the known factors. The inverse only receives a product
and a rounded coefficient, and the modular checks only see the resulting short interval.
"""
import argparse,json,subprocess
from pathlib import Path
from math import isqrt,log2
from statistics import median
from tempfile import TemporaryDirectory
from flint import arb,fmpq,ctx

ROOT=Path(__file__).resolve().parent
ctx.prec=2304
QHALF=arb(fmpq(1,2))


def load(name):
    return json.loads((ROOT/name).read_text())


def supply():
    answers=load("cohort-answers.json")
    obs={}
    for key,pair in answers.items():
        p,q=map(int,pair);value=2*arb(p).log()*arb(q).log()
        bins={}
        for b in (1002,1022):
            v=((1<<b)*value+QHALF).floor().unique_fmpz()
            if v is None:raise ArithmeticError("ambiguous supplied integer reading")
            bins[str(b)]=str(v)
        obs[key]=bins
    (ROOT/"results"/"coefficient-supplied.json").write_text(json.dumps(obs,separators=(",",":"))+"\n")


def endpoints(n,y,b):
    root=arb(n).sqrt();logn=arb(n).log();top=logn**2/2
    zmax=(arb((1<<1024)-1)/root).log()
    maxsquare=zmax**2
    def halfsum(twice_y):
        value=arb(fmpq(twice_y,1<<(b+1)))
        xsq=((top-value)/2).nonnegative_part().min(maxsquare)
        return root*xsq.sqrt().cosh()
    hlo=halfsum(2*y+1);hhi=halfsum(2*y-1)
    lo=hlo.ceil().unique_fmpz();hi=hhi.floor().unique_fmpz()
    if lo is None or hi is None:raise ArithmeticError("increase working precision")
    return int(lo),int(hi)


def audit():
    nums=load("cohort-public.json")
    obs=load("results/coefficient-supplied.json")
    jobs=[];fine={};widths=[]
    for key,raw in nums.items():
        n=int(raw)
        for b in (1022,1002):
            a,z=endpoints(n,int(obs[key][str(b)]),b)
            assert 1<=z-a+1<=1<<(1024-b-2)
            if b==1022:
                assert a==z
                disc=a*a-n;r=isqrt(disc)
                assert r*r==disc and (a+r)*(a-r)==n
                fine[key]=a
            else:
                jobs.append((key,n,a,z-a+1));widths.append(z-a+1)
    data="".join(f"{key} {n} {a} {width}\n" for key,n,a,width in jobs)
    with TemporaryDirectory() as td:
        exe=Path(td)/"sieve"
        subprocess.run(["g++","-O3","-std=c++17",str(ROOT/"half_sum_sieve.cpp"),"-lgmpxx","-lgmp","-o",str(exe)],check=True)
        result=subprocess.run([exe],input=data,text=True,capture_output=True,check=True)
    maximum=0
    for line,(key,n,a,ww) in zip(result.stdout.splitlines(),jobs,strict=True):
        items=line.split();assert items[0]==key and int(items[1])==ww
        count=int(items[10]);offsets=list(map(int,items[11:]))
        assert count==len(offsets)
        maximum=max(maximum,count)
        halves=[a+i for i in offsets if isqrt((a+i)**2-n)**2==(a+i)**2-n]
        assert halves==[fine[key]]
    out={"input":"both columns of readings computed from the disclosed factors",
         "input_count":len(jobs),"exact_recoveries_from_1022_fractional_bits":len(fine),
         "exact_recoveries_from_1002_fractional_bits_and_window":len(jobs),
         "1002_fractional_bit_candidate_count_min_median_max":[min(widths),median(widths),max(widths)],
         "maximum_final_local_survivors_at_1002_fractional_bits":maximum}
    (ROOT/"results"/"coefficient-resolution.json").write_text(json.dumps(out,indent=2)+"\n");print(out)
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("mode",choices=["supply","audit"]);args=p.parse_args()
    supply() if args.mode=="supply" else audit()
