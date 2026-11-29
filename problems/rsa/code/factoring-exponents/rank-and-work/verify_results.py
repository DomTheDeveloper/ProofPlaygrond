"""Check saved factorizations and large-prime certificates without rerunning the solvers."""
import argparse
import json
from math import isqrt
from pathlib import Path
from sympy import isprime

def verify_proth(n, k, e, a):
    k=int(k)
    assert 0<k<1<<e and k%2==1
    assert n==(k<<e)+1 and pow(a,(n-1)//2,n)==n-1

def verify(rows):
    for r in rows:
        n,p,q=map(int,(r["n"],r["p"],r["q"]))
        assert 1<p<=q and p*q==n and n.bit_length()==r["bits"]
        c=r["certificate"]
        if c is None:
            assert q<2**64 and isprime(p) and isprime(q)
        elif r["kind"]=="small_factor":
            assert all(p%i for i in range(2,isqrt(p)+1))
            verify_proth(q,c["k"],c["e"],c["a"])
        else:
            verify_proth(p,c["k1"],c["e"],c["a1"])
            verify_proth(q,c["k2"],c["e"],c["a2"])
            assert (q-p).bit_length()==c["gap_bits"]
            u,v=(3,2) if r["kind"]=="weighted_gap" else (1,1)
            k=u*v
            assert r["winning_multiplier"]==k and r["hybrid_path"]=="gap"
            low=isqrt(4*k*n)
            if low*low<4*k*n: low+=1
            if low%2!=(k%2==0): low+=1
            x=u*p+v*q
            tests=(x-low)//2+1
            assert x*x-4*k*n==(u*p-v*q)**2
            assert c["predicted_gap_tests"]==r["winning_checks"]==tests
            if k>1:
                assert (p+q)//2-isqrt(n)==int(c["plain_gap_tests"])
                assert abs(u*p-v*q).bit_length()==c["weighted_gap_bits"]
    print(f"Verified {len(rows)} products and both factors of each, including the recorded Proth certificates.")
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("measurements",nargs="?",type=Path,default=Path(__file__).resolve().parents[3] / "artifacts/factoring-exponents/rank-and-work/measurements.json")
    args=ap.parse_args()
    verify(json.loads(args.measurements.read_text()))
