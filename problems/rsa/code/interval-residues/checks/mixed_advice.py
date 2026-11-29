"""Isolate the 256/256 experiment: generate the explicit advice before calling the decoder."""
from math import isqrt
from pathlib import Path
import json, sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from decoder import balanced_bounds, coordinate, from_directions, recover
from signature import balanced_sum_interval


def sum_bin(N, bits, index):
    low,high=balanced_sum_interval(N)
    width=1 << max(0,(high-low).bit_length()-bits)
    start=low+index*width
    end=min(start+width-1,high)
    if not low<=start<=end<=high:
        raise ValueError("the proposed bin lies outside the balanced sum interval")
    return start,end


def public_interval(N, start, end):
    # The smaller continuous root decreases as the factor sum increases.
    lo,hi=balanced_bounds(N)
    lower=(end-isqrt(end*end-4*N)-1)//2
    upper=(start-isqrt(start*start-4*N)+1)//2
    return max(lo,lower),min(hi,upper)


def main():
    refs=json.loads((ROOT/'checks/example_labels.json').read_text())
    panels=json.loads((ROOT/'data/unsigned.json').read_text())
    advice={}
    for r in refs:
        p,q=sorted(map(int,(r["p"],r["q"])))
        N=p*q
        low,high=balanced_sum_interval(N)
        width=1<<((high-low).bit_length()-256)
        advice[str(r["label"])]=dict(sum_bin=(p+q-low)//width,residue=p%2**256)
    cases=json.loads((ROOT/'data/examples.json').read_text())
    out={}
    for case in cases:
        k,N=str(case["label"]),int(case["N"]); a=advice[k]
        start,end=sum_bin(N,256,a["sum_bin"])
        interval=public_interval(N,start,end)
        hints=from_directions(N,panels[k][:8])
        _,X=coordinate(*interval,2**256,a["residue"])
        ds,info=recover(N,hints,interval=interval,K=2**256,residue=a["residue"],errors=1,dimension_limit=12)
        assert len(ds)==1 and N%ds[0]==0
        out[k]=dict(**a,interval=interval,radius_bits=X.bit_length(),dimension=info["dimension"],
                    factors=[N//ds[0],ds[0]])
    (ROOT/'checks/mixed_advice.json').write_text(json.dumps(out,indent=2)+'\n')
    print("256/256 and eight unsigned equations",[(k,v["dimension"]) for k,v in out.items()])


if __name__=="__main__":
    main()
