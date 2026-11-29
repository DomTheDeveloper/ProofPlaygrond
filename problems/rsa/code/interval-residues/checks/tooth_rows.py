"""Make the actual prime-row decisions on small balanced products, using only N."""
from math import isqrt
from pathlib import Path
import json, sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from signature import checkpoints, balanced_sum_interval, interval_hit


def row_search(N):
    primes=[k for k in range(2,isqrt(2*N)+1) if all(k%d for d in range(2,isqrt(k)+1))]
    rows=[q for q in primes if q>isqrt(N)]
    base,target=checkpoints(N)
    left,right=0,len(rows)-1
    low,high=balanced_sum_interval(N)
    result=[]
    while left<right:
        mid=(left+right+1)//2
        B=rows[mid]
        cut=(B*B+N+B-1)//B
        exists=interval_hit(N,base,target,max(low,cut),high)
        result.append(dict(prime_row_threshold=B,sum_threshold=cut,right=exists))
        if exists:
            left,low=mid,max(low,cut)
        else:
            right,high=mid-1,min(high,cut-1)
    q=rows[left]
    assert N%q==0
    p=N//q
    i,j=primes.index(p)+1,primes.index(q)+1
    position=(j-1)*(j-2)//2+i
    return dict(N=N,pair=[q,p],rows=rows,steps=result,one_based_position=position,oeis_index=position+1)


if __name__=="__main__":
    results=[row_search(N) for N in (667,1591,2501)]
    (ROOT/'checks/tooth_rows.json').write_text(json.dumps(results,indent=2)+'\n')
    print([(r['N'],r['oeis_index'],[(x['prime_row_threshold'],x['right']) for x in r['steps']]) for r in results])
