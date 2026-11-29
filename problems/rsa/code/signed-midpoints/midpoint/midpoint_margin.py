"""Check a fixed half-sum window centered on the original arithmetic threshold."""
from collections import Counter
from math import isqrt,log2
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from time import monotonic
import json, subprocess
from joint_characters import integer_cut

ROOT=Path(__file__).resolve().parent


def main():
    cases=json.loads((ROOT/"cohort-public.json").read_text())
    controls=json.loads((ROOT/"results"/"control-products.json").read_text())
    common=json.loads((ROOT/"results"/"common-products.json").read_text())
    extra={**{k:v for k,v in controls.items() if k.startswith("arithmetic")},
           **common}
    cases.update(extra)
    K=1<<20
    work=[]
    for name,raw in cases.items():
        n=int(raw);t=integer_cut(n);f=(t*t+n)//(2*t);start=f-K//2+1
        assert start>isqrt(n)+1
        work.append((name,n,start))
    data="".join(f"{key} {n} {start} {K}\n" for key,n,start in work)
    with TemporaryDirectory() as td:
        exe=Path(td)/"half-sums"
        subprocess.run(["g++","-O3","-std=c++17",str(ROOT/"half_sum_sieve.cpp"),"-lgmpxx","-lgmp","-o",str(exe)],check=True)
        clock=monotonic()
        out=subprocess.run([exe],input=data,text=True,capture_output=True,check=True)
        duration=monotonic()-clock
    stages=("64_and_27","11","23","47","71","113","179","719")
    scored={};controls_out={};num=Counter();depth=Counter();gap_bits=[];gap_int=[]
    for line,(key,n,start) in zip(out.stdout.splitlines(),work,strict=True):
        a=line.split();t=integer_cut(n)
        assert a[0]==key and int(a[1])==K
        last=int(a[2]);counts=list(map(int,a[3:3+len(stages)]));off=list(map(int,a[3+len(stages):]))
        assert len(off)==counts[-1]
        fact=[]
        for e in off:
            h=start+e;dd=h*h-n;z=isqrt(dd)
            if dd==z*z:
                p,q=h+z,h-z
                assert p*q==n and p>q>1
                fact.append({"p":str(p),"q":str(q),"offset_from_arithmetic_cut":p-t,
                             "offset_in_half_sum_window":e})
        if key in extra:
            assert len(fact)==1
            controls_out[key]={"N":str(n),"t":str(t),"counts":dict(zip(stages,counts)),
                               "first_integer_half_sum":str(start),"factorization":fact[0]}
            continue
        assert counts[-1]==0 and last and not fact
        lower_h=start-1;upper_h=start+K
        ldisc=lower_h*lower_h-n;udisc=upper_h*upper_h-n
        lower_p=lower_h+isqrt(ldisc)
        upper_p=upper_h+isqrt(udisc)+int(isqrt(udisc)**2!=udisc)
        gap=min(t-lower_p,upper_p-t)
        assert gap>0
        num.update(dict(zip(stages,counts)));depth[last]+=1
        gap_bits.append(log2(gap));gap_int.append(gap)
        scored[key]={"certified_min_abs_p_minus_t":str(gap),"last_odd_prime":last,
                     "stage_counts":counts}
    s={"window":K,"cohort_size":len(scored),"total_half_sums_checked":len(scored)*K,
       "zero_local_survivor_cases":len(scored),"ordinary_first_directions_from_margin":0,
       "stage_counts":num,"largest_odd_prime_needed":max(depth),"distribution_last_prime":depth,
       "minimum_certified_distance":[min(gap_int),median(gap_int),max(gap_int)],
       "log2_minimum_distance":[min(gap_bits),median(gap_bits),max(gap_bits)],
       "coefficient_error_sufficient": "2^-1003","designed_controls":controls_out,"scan_seconds":duration}
    (ROOT/"results"/"midpoint-margin.json").write_text(json.dumps(s,indent=2)+"\n")
    (ROOT/"results"/"midpoint-margin-cases.json").write_text(json.dumps(scored,separators=(",",":"))+"\n")
    print({k:v for k,v in s.items() if k not in ("designed_controls","distribution_last_prime")})
    print("controls",[(k,v["factorization"]["offset_from_arithmetic_cut"],v["counts"]["719"]) for k,v in controls_out.items()])
if __name__=="__main__":main()
