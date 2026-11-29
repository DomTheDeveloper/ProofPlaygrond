"""Exercise interval membership for collisions, public searches, and large table-size estimates."""
from pathlib import Path
from hashlib import shake_256
from math import isqrt, log2, prod
import json, sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from signature import balanced_sum_interval, interval_hit, split_sum


def next_prime(n):
    n=n|1
    while any(n%d==0 for d in range(3,isqrt(n)+1,2)):
        n+=2
    return n


def independent_product(bits, seed):
    # Draw the prime candidates independently and require only equal bit size
    # and the requested product length. The solver sees just the returned N.
    length=(bits+7)//8
    for retry in range(100):
        values=[]
        for side in (b"p",b"q"):
            raw=shake_256(b"sums v1:"+seed+side+bytes([retry])).digest(length)
            start=(int.from_bytes(raw,"big")%(1<<(bits-1)))+(1<<(bits-1))
            values.append(next_prime(start))
        p,q=values
        if p!=q and max(p,q).bit_length()==bits and (p*q).bit_length()==2*bits:
            return p*q
    raise AssertionError("generation exhausted")


def main():
    intervals=0
    for N,bases in ((15,[1,4]),(25,[4,14]),(35,[2,3]),(77,[10,13])):
        for y in range(12):
            target=tuple(pow(a,y,N) for a in bases)
            for lo in range(11):
                for hi in range(lo-1,13):
                    expected=any(tuple(pow(a,x,N) for a in bases)==target for x in range(lo,hi+1))
                    assert interval_hit(N,bases,target,lo,hi)==expected
                    intervals+=1
    results=[]
    products=[2501]
    for bits in (16,24,32,36):
        p=next_prime(3*2**(bits-2)+19)
        q=next_prime(7*2**(bits-3)+101)
        products.append(p*q)
    products.extend(independent_product(36,bytes([i])) for i in range(4))
    products.append(independent_product(40,b"80-bit"))
    for pos,N in enumerate(products):
        factors,path,entries=split_sum(N,step_limit=450000)
        assert factors and prod(factors)==N
        results.append(dict(N=N,bits=N.bit_length(),factors=factors,path=path,entries=entries,
                            generation="independent prime candidates" if pos>=5 else "fixed example"))
    large={}
    for row in json.loads((ROOT/"data/examples.json").read_text()):
        lo,hi=balanced_sum_interval(int(row["N"]))
        entries=isqrt(hi-lo)+1
        large[str(row["label"])]=dict(width_bits=(hi-lo+1).bit_length(),entries_bits=entries.bit_length(),
                                      entries_log2=round(log2(entries),4))
    result=dict(exhaustive_interval_queries=intervals,searches=results,large_table_estimates=large)
    (ROOT/"checks/search_trials.json").write_text(json.dumps(result,indent=2)+"\n")
    print([(r["bits"],r["entries"]) for r in results],large,flush=True)


if __name__=="__main__":
    main()
