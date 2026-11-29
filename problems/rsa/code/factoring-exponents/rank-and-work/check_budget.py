"""Compare fixed collision budgets on separate semiprimes and on prime inputs."""
from pathlib import Path
from statistics import median
import argparse,json
from check_blocks import test_prime,timed
root=Path(__file__).resolve().parent
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",type=Path,default=root/"block_factor")
    ap.add_argument("--json",type=Path)
    args=ap.parse_args()
    rows=[]
    for category,bits,reps in (("semiprime",64,5),("semiprime",72,5),("semiprime",80,5),("prime",40,3)):
        numbers=[]
        for j in range(reps):
            if category=="prime":
                numbers.append(test_prime(bits,f"budget-validation/p/{j}"))
            else:
                numbers.append(test_prime(bits//2,f"budget-validation/a/{bits}/{j}")*
                               test_prime(bits//2,f"budget-validation/b/{bits}/{j}"))
        for budget in (16,64,256,1024,4096):
            out,_=timed([args.binary.resolve(),f"--budget={budget}",*numbers])
            times=[]
            for number,line in zip(numbers,out.splitlines(),strict=True):
                n,d,q,_,_,_,secs,*_=line.split()
                assert int(n)==number==int(d)*int(q) and ((int(d)==1)==(category=="prime"))
                times.append(float(secs))
            rows.append(dict(kind=category,bits=bits,budget=budget,seconds=times))
            print(category,bits,budget,median(times),flush=True)
    if args.json: args.json.write_text(json.dumps(rows,indent=2)+"\n")
