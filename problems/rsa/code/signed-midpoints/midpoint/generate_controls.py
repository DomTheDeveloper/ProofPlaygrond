"""Design labeled mathematical examples with prescribed offsets from two different cuts."""
import json
from math import isqrt
from pathlib import Path
from flint import fmpz

ROOT=Path(__file__).resolve().parent
U=(1<<1024)-1


def log_cut(root):
    return root + isqrt(U-root)


def make_controls():
    result={}
    cases=[("arithmetic",z) for z in (-1,0,1)]+[("logarithmic",z) for z in (-1,0,1)]
    for name,e in cases:
        for line in (ROOT/"design-pool.txt").read_text().splitlines():
            p=int(line);desired=p-e
            if not 89*(1<<1024)<=100*p<=97*(1<<1024):continue
            if name=="arithmetic":
                rs=(2*desired-U-1,2*desired-U)
            else:
                gap=isqrt(U-desired)
                rs=range(desired-gap-3,desired-gap+4)
            found=False
            for r in rs:
                t=(r+1+U)//2 if name=="arithmetic" else log_cut(r)
                if t!=desired:continue
                lo=(r*r+p-1)//p;hi=((r+1)**2-1)//p
                for q in range(lo|1,hi+1,2):
                    if not 1<<1023<=q<p or not fmpz(q).is_probable_prime():continue
                    n=p*q
                    if n.bit_length()!=2048 or isqrt(n)!=r:continue
                    label=name+("-minus" if e==-1 else "-equal" if e==0 else "-plus")
                    result[label]={"N":str(n),"p":str(p),"q":str(q),"t":str(t),"coordinate":name,"offset":e}
                    found=True;break
                if found:break
            if found:break
        else:raise RuntimeError("pool did not give requested control")
    for name,v in result.items():
        assert int(v["p"])-int(v["t"])==v["offset"]
    out=ROOT/"results"/"boundary-controls.json"
    out.write_text(json.dumps(result,indent=2)+"\n")
    (ROOT/"results"/"control-products.json").write_text(json.dumps({k:v["N"] for k,v in result.items()},indent=2)+"\n")
    print([(k,int(v["p"])-int(v["q"])>1<<1000) for k,v in result.items()])

if __name__=="__main__":make_controls()
