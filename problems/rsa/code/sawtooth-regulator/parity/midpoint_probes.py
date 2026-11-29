"""Compare exactly the signs at prescribed odd arguments around the first 15 cuts."""
import itertools
import json
from math import gcd, isqrt, log2, prod
from pathlib import Path

from flint import fmpz

HERE=Path(__file__).resolve().parent
ODD_PRIMES=(3,5,7,11,13,17,19,23,29,31)


def build():
    n=int(json.loads((HERE/"number-15.json").read_text())["n"])
    controls=[json.loads(p.read_text())["n"] for p in sorted(HERE.glob("case-????.json"))]
    assert len(controls)==16
    ds=[fmpz(4*v) for v in [n]+controls]
    kernels=sorted(prod(subset) for k in range(len(ODD_PRIMES)+1)
                   for subset in itertools.combinations(ODD_PRIMES,k))
    nodes=[(isqrt(n)+1,(1<<1024)-1)]
    stats=[]
    all_x=set()
    for _ in range(4):
        children=[]
        for left,right in nodes:
            m=(left+right)//2
            children.extend(((left,m),(m+1,right)))
            cnt={-1:0,1:0}
            offsets=[]
            for u in kernels:
                r=isqrt((m-1)//u)
                r-=1-r%2
                for side,z in (("L",r),("R",r+2)):
                    x=u*z*z
                    assert (side=="L" and x<m) or (side=="R" and x>m)
                    assert x not in all_x and left<=x<=right
                    all_x.add(x)
                    v=int(ds[0].jacobi(x))
                    assert v in (-1,1) and all(int(d.jacobi(x))==v for d in ds[1:])
                    offsets.append(abs(x-m))
                    cnt[v]+=1
            stats.append(dict(ordinal=len(stats),negative=cnt[-1],positive=cnt[1],
                              max_offset=max(offsets),min_offset=min(offsets)))
        nodes=children
    return dict(cuts=len(stats),inputs=len(ds),distinct_arguments=len(all_x),
                direct_character_evaluations=len(all_x)*len(ds),checks=stats,
                max_absolute_offset_bits=max(i["max_offset"] for i in stats).bit_length())

if __name__=="__main__":
    data=build()
    (HERE/"midpoint-probes.json").write_text(json.dumps(data,indent=2)+"\n")
    print({k:v for k,v in data.items() if k!="checks"})
