"""Run exact character-parity bisection on products of two distinct odd primes of equal bit length."""
import itertools
import json
from math import gcd, isqrt, prod
from pathlib import Path
from time import perf_counter

from flint import fmpz, fmpz_mod_poly_ctx

HERE = Path(__file__).resolve().parent


def domain(n):
    factor_bits = (n.bit_length() + 1) // 2
    return isqrt(n) + 1, (1 << factor_bits) - 1


def odds(left, right):
    first = left | 1
    return first, (right - first) // 2 + 1


def signed_sum(n, left, right):
    first, _ = odds(left, right)
    d = fmpz(4*n)
    return sum(int(d.jacobi(j)) for j in range(first, right+1, 2))


def direct_bit(n, left, right):
    _, count = odds(left,right)
    return (count - signed_sum(n,left,right)) % 2


def product_bit(n, left, right):
    """Compute exactly the zero-count parity on this promised interval."""
    first, count = odds(left, right)
    if count < 64:
        return int(gcd(n,prod(range(first, right+1, 2))) != 1)
    block = isqrt(count)
    full, remainder = divmod(count, block)
    ctx = fmpz_mod_poly_ctx(n)
    factors = [ctx([2*i,1]) for i in range(block)]
    while len(factors) > 1:
        end = len(factors) - (len(factors)%2)
        combined = [factors[i] * factors[i+1] for i in range(0,end,2)]
        if end < len(factors):
            combined.append(factors[-1])
        factors = combined
    points = [first + 2*j*block for j in range(full)]
    values = factors[0].multipoint_evaluate(points)
    acc = 1
    for value in values:
        acc = (acc*int(value)) % n
    for i in range(remainder):
        acc = (acc*(first + 2*(full*block+i))) % n
    return int(gcd(acc,n) != 1)


def recover(n, oracle):
    left,right=domain(n)
    path=""
    while left<right:
        m=(left+right)//2
        if oracle(n,left,m):
            path+="L"
            right=m
        else:
            path+="R"
            left=m+1
    assert n%left==0 and 1 < left < n
    return left, path


def timed(n, oracle):
    t=perf_counter()
    p,path=recover(n,oracle)
    return dict(p=p,q=n//p,path=path,cuts=len(path),seconds=round(perf_counter()-t,6))


def tests():
    small_primes=[x for x in range(3,512,2) if all(x%d for d in range(3,isqrt(x)+1,2))]
    checked_cuts=0
    count=0
    for q,p in itertools.combinations(small_primes,2):
        if q.bit_length()!=p.bit_length():
            continue
        n=p*q
        left,right=domain(n)
        while left<right:
            mid=(left+right)//2
            bit=direct_bit(n,left,mid)
            assert bit == (left <= p <= mid) == product_bit(n,left,mid)
            checked_cuts+=1
            if bit:
                right=mid
            else:
                left=mid+1
        assert left==p
        count+=1
    rows=[]
    for n in (667,215291560049347,10109733565296434921):
        first,upper=domain(n)
        mid=(first+upper)//2
        row=dict(n=n,bits=n.bit_length(),first_interval=[first,mid],
                 odd_count=odds(first,mid)[1],block=timed(n,product_bit))
        if n.bit_length()<=48:
            row["first_signed_sum"]=signed_sum(n,first,mid)
            row["direct"]=timed(n,direct_bit)
            assert row["direct"]["path"]==row["block"]["path"]
        rows.append(row)
        print(n,row["block"],flush=True)
    result=dict(exhaustive_products=count,exhaustive_cuts=checked_cuts,inputs=rows)
    (HERE/"parity-trials.json").write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    tests()
