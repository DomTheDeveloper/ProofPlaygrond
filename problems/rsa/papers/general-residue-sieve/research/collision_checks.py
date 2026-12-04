"""Exhaustive equivalence checks and reproducible, generated mathematical benchmarks."""
import argparse
from fractions import Fraction
from itertools import combinations, product, permutations
import json
from math import gcd, isqrt, prod
from pathlib import Path
from random import Random
from time import perf_counter
from flint import fmpz

from block_sieve import factor_block
from collision_sieve import compact, solve


def falling(n,k):
    return prod(n-i for i in range(k)) if k<=n else 0


def exhaustive():
    checked = 0
    for n in (6, 10, 14, 15, 21, 22, 26, 33, 35, 39, 49):
        for length in range(5):
            for xs in combinations(range(min(n,13)),length):
                expected = any(1<gcd(n,x-y)<n for x,y in combinations(xs,2))
                result = solve(n,list(xs)+list(xs[:2]))
                assert (result["status"]=="factor")==expected
                checked += 1
    all_square = solve(15,[0,10,6,1])
    assert all_square["discriminant_gcd"]==15 and all_square["selected_derivative_gcd_is_full"]
    blocks = 0
    for n in range(2,2001):
        for width in [1,2,3,5,7,None]:
            result = factor_block(n,width)
            bound = result['width']**2
            least = next((k for k in range(2,isqrt(n)+1) if n%k==0),None)
            assert (result["status"]=="factor")==bool(least and least<=bound)
            if result["status"]=="prime":
                assert least is None
            blocks += 1
    laws = 0
    for p,q in [(2,3),(2,5),(3,5)]:
        n = p*q
        for s in range(5):
            samples = combinations(range(n),s)
            misses, total = 0,0
            for xs in samples:
                misses += not any(gcd(n,x-y)>1 for x,y in combinations(xs,2))
                total+=1
            assert Fraction(misses,total)==Fraction(falling(p,s)*falling(q,s),falling(n,s))
            # With replacement, Stirling numbers count the common partition of samples.
            stir = [1]
            for _ in range(s):
                stir = [0]+[j*(stir[j] if j<len(stir) else 0)+stir[j-1] for j in range(1,len(stir)+1)]
            misses = sum(not any(1<gcd(n,x-y)<n for x,y in combinations(xs,2))
                         for xs in product(range(n), repeat=s))
            assert misses==sum(a*falling(p,j)*falling(q,j) for j,a in enumerate(stir))
            laws+=2
    return dict(pair_lists=checked,block_tests=blocks,birthday_laws=laws,saturation_witness=all_square)


def make(bits,seed):
    rng=Random((seed<<10)+bits)
    def prime():
        while True:
            a = rng.getrandbits(bits//2) | (1<<(bits//2-1)) | 1
            if fmpz(a).is_prime():
                return a
    while True:
        p,q = sorted((prime(),prime()))
        if p!=q and (p*q).bit_length()==bits:
            return p*q,[p,q]


def benchmark(bit_sizes):
    rows = []
    for bits in bit_sizes:
        t=perf_counter()
        n, labels=make(bits,421304)
        generation=perf_counter()-t
        start=perf_counter(); result=factor_block(n); elapsed=perf_counter()-start
        assert sorted((result['factor'],result['cofactor']))==labels
        row=dict(bits=bits,N=str(n),expected=labels,setup_seconds=generation,
                 online_seconds=elapsed, **compact(result))
        rows.append(row)
        print(bits,row['width'],round(elapsed,5),flush=True)
    return rows


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output",type=Path,default=Path(__file__).with_name("collision_checks.json"))
    ap.add_argument("--widths",type=int,nargs="+",default=[32,40,48,56,64])
    a=ap.parse_args()
    data=dict(small=exhaustive(), ordinary_balanced=benchmark(a.widths),seed=421304)
    a.output.write_text(json.dumps(data,indent=2)+"\n")
