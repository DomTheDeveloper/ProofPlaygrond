"""Exhaustively check signature uniqueness on small sum windows and equality on large products."""
from math import isqrt
from pathlib import Path
import json, sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from signature import checkpoints


def prime(x):
    return x>=2 and all(x%d for d in range(2,isqrt(x)+1))


def case(p,q):
    p,q=sorted((p,q))
    N=p*q
    bases, target=checkpoints(N)
    S=p+q
    assert [pow(u,S,N) for u in bases]==target
    bottom=isqrt(4*N-1)+1
    top=isqrt(9*N//2)
    assert bottom<=S<=top and top-bottom<q-1
    # Check injectivity on every point, including points unequal to the true sum.
    seen=set()
    current=[pow(u,bottom,N) for u in bases]
    for _ in range(bottom,top+1):
        seen.add(tuple(current))
        current=[v*u%N for v,u in zip(current,bases)]
    return len(seen)==top-bottom+1, top-bottom+1


def main():
    primes=[p for p in range(257,1024) if prime(p)]
    ok=largest=num=0
    for i,p in enumerate(primes):
        for q in primes[i+1:]:
            if 2*p<=q:
                break
            hit,width=case(p,q)
            ok+=hit
            num+=1
            largest=max(largest,width)
    labels=json.loads((ROOT/'checks/example_labels.json').read_text())
    controls=json.loads((ROOT/'checks/control_labels.json').read_text())
    large=[(int(r['p']),int(r['q'])) for r in labels]+[tuple(map(int,r)) for r in controls]
    for p,q in large:
        N=p*q
        bases,target=checkpoints(N)
        assert [pow(u,p+q,N) for u in bases]==target
    result=dict(small_balanced_products=num,small_injective=ok,largest_window=largest,
                large_equalities=len(large),bases_per_input=4,seed="four public units, v1")
    print(result,flush=True)
    (ROOT/'checks/signature.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=="__main__":
    main()
