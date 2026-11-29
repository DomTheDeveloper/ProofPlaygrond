"""Record the exact half-interval decisions from labels, solely to audit where an oracle is needed."""
from math import isqrt
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1]


def path(n, true_sum):
    lo, hi = isqrt(4*n-1)+1,isqrt(9*n//2)
    start=[lo,hi]
    word=[]
    while lo<hi:
        mid=(lo+hi)//2
        if true_sum<=mid:
            hi=mid
            word.append("L")
        else:
            lo=mid+1
            word.append("R")
    assert lo==true_sum
    return dict(interval=start,target=true_sum,length=len(word),path="".join(word))


if __name__=="__main__":
    rows=json.loads((ROOT/'checks/example_labels.json').read_text())
    paths={str(r["label"]):path(int(r["p"])*int(r["q"]),int(r["p"])+int(r["q"])) for r in rows}
    paths["2501"]=path(2501,102)
    assert paths["2501"]["path"]=="LLR"
    (ROOT/'checks/paths.json').write_text(json.dumps(paths,indent=2)+'\n')
    print([(k,v["length"]) for k,v in paths.items()])
