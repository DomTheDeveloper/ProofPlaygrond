"""Audit how far consecutive impossible half-sums move the lower bound on p."""
from collections import Counter
from math import isqrt,log2
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from time import monotonic
import json,subprocess

ROOT=Path(__file__).resolve().parent


def main():
    cases=json.loads((ROOT/"cohort-public.json").read_text())
    runs=[(key,int(n),1<<20) for key,n in cases.items()]
    runs.append(("extended-01913",int(cases["holdout-01913"]),1<<30))
    request="".join(f"{key} {n} {isqrt(n)+1} {k}\n" for key,n,k in runs)
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/"local-squares"
        subprocess.run(["g++","-O3","-std=c++17",str(ROOT/"half_sum_sieve.cpp"),"-lgmpxx","-lgmp","-o",str(exe)],check=True)
        start=monotonic()
        res=subprocess.run([exe],input=request,capture_output=True,text=True,check=True)
        elapsed=monotonic()-start
    stages=("64_and_27","11","23","47","71","113","179","719")
    out={};hist=Counter();totals=Counter()
    for line,case in zip(res.stdout.splitlines(),runs,strict=True):
        key,n,k=case
        parts=line.split();assert parts[0]==key and int(parts[1])==k
        last=int(parts[2]);remaining=list(map(int,parts[3:]))
        assert len(remaining)==len(stages) and remaining[-1]==0 and last
        root=isqrt(n);H=root+1+k
        discr=H*H-n
        cutoff=H+isqrt(discr)+(isqrt(discr)**2<discr)-1
        # Every integer p <= cutoff has integer half-sum below H.
        assert (cutoff*cutoff+n)<2*H*cutoff
        assert (cutoff+1)**2+n>=2*H*(cutoff+1)
        row={"denied_half_sums":k,"largest_odd_prime_needed_after_64_and_27":last,
             "stage_counts":dict(zip(stages,remaining)),"proven_right_of":str(cutoff),
             "excluded_prime_positions_log2":log2(cutoff-root)}
        out[key]=row
        if key!="extended-01913":
            hist[last]+=1
            totals.update(dict(zip(stages,remaining)))
    normal=[v["excluded_prime_positions_log2"] for k,v in out.items() if k!="extended-01913"]
    summary={"products":len(cases),"sum_window":1<<20,"total_positions":len(cases)*(1<<20),
             "max_prime":max(hist),"hist_last_prime":hist,"aggregated_stage_counts":totals,
             "excluded_positions_log2":[min(normal),median(normal),max(normal)],"extended":out["extended-01913"],
             "seconds_all_including_extended":elapsed}
    (ROOT/"results"/"diagonal-cases.json").write_text(json.dumps(out,separators=(",",":"))+"\n")
    (ROOT/"results"/"diagonal-summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print({k:v for k,v in summary.items() if k not in ("hist_last_prime","extended")})
    print("extended",out["extended-01913"])
if __name__=="__main__":main()
