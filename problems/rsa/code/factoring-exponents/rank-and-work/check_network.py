"""Check exact extraction, realistic prefix clamping, and the odd-modulus variant."""
from math import isqrt
from pathlib import Path
import json
import statistics
import time
from one_pass import multiplier, solve

def factors_by_trial(n):
    m=n
    factors=[]
    for i in range(2,isqrt(n)+1):
        while m%i==0:
            factors.append(i)
            m//=i
    if m>1:
        factors.append(m)
    return tuple(factors)

def run():
    group=[(n,factors_by_trial(n)) for n in range(4,256)]
    group=[(n,f) for n,f in group if len(f)==2]
    fixture=[(n,factors_by_trial(n)) for n in (259,299,437,713,851,899,943,961,989,1003)]
    cases=group+fixture
    for n,truth in cases:
        assert len(truth)==2,(n,truth)
        for method in ("packed","gradient","prefix","witness"):
            assert solve(n,method)[0]==truth,(n,method)
        assert solve(n,"packed",odd_base=True)[0]==truth
    print(f"All {len(group)} semiprimes below 256 and {len(fixture)} additional products passed all five paths.")
    stats={}
    for n in (143,221,899):
        out={}
        for method in ("packed","gradient","prefix","witness"):
            t=[]
            for _ in range(5):
                start=time.perf_counter()
                f,ops,passes=solve(n,method)
                t.append(time.perf_counter()-start)
            out[method]=dict(factors=f,operations=ops,passes=passes,median_seconds=statistics.median(t))
        stats[n]=out
        print(n,out)
    for b in (8,10,16):
        print("public network",b,multiplier((b+1)//2,b-1).width)
    return stats
if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--json",type=Path)
    args=parser.parse_args()
    data=run()
    if args.json: args.json.write_text(json.dumps(data,indent=2)+"\n")
