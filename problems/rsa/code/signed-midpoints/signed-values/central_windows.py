"""Directed public windows for the critical-line L-value when the two factors are hidden."""
from collections import Counter
from pathlib import Path
import json
from dyadic import Fixed, beta

DATA=Path(__file__).resolve().parent/"data"


def run(cohort="holdout"):
    full=json.loads((DATA/(cohort+"-products.json")).read_text())
    f=Fixed(640);b=beta(f,1);one=f.constant(1);upper=(1<<1024)-1
    root_upper=f.root(upper,1);inv_upper=f.divide_positive(one,root_upper)
    twice=f.add(b,b);records={};one_counts=Counter();two_counts=Counter()
    for key,raw in full.items():
        n=int(raw);eta=1 if n%4==1 else -1;sqr=f.root(n,1)
        inverse=f.divide_positive(one,sqr)
        centre=f.multiply(b,f.add(one,inverse) if eta==1 else f.subtract(one,inverse))
        h=f.divide_positive(root_upper,sqr)
        largest=f.multiply(b,f.add(h,inv_upper) if eta==1 else f.subtract(h,inv_upper))[1]
        smallest=f.multiply(twice,f.unit_power(n,2))[0] if eta==1 else 0
        one_radius=largest+(centre[1]-centre[0]+1)//2
        two_radius=(largest-smallest+centre[1]-centre[0]+1)//2
        for digits in (511,512,513,514,515,516,517,518,519,520,521,522,524,526):
            if one_radius <= 1<<(f.bits-digits):
                one_counts[digits]+=1
            if eta==1 and two_radius <= 1<<(f.bits-digits):
                two_counts[digits]+=1
        records[key]={"eta":eta,"baseline_ticks":[str(i) for i in centre],
                      "absolute_deviation_ticks":[str(smallest),str(largest)]}
    out={"scale_power":f.bits,"single_interval_counts":one_counts,
         "two_interval_counts_among_equal_residues":two_counts,"records":records}
    (DATA/(cohort+"-public-central-windows.json")).write_text(json.dumps(out,separators=(",",":"))+"\n")
    print(cohort,dict(one_counts),dict(two_counts))


if __name__=="__main__":
    import sys
    run(sys.argv[1] if len(sys.argv)>1 else "holdout")
