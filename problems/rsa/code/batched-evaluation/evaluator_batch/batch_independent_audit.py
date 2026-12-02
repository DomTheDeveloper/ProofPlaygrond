"""Independent bounded correctness checks; no timing measurements."""
from collections import Counter
from hashlib import sha256
import json
from math import factorial, gcd, isqrt
from pathlib import Path
from random import Random
import sys
sys.dont_write_bytecode = True
from batch_kernel import PolynomialKernel, OperationCounts, consecutive_block_products
from batch_kernel import factorial_mod_batched, factorial_gcd, recover_factor
from batch_kernel import semiprime_small_factor, semiprime_pointwise

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "batch_kernel.py"


def trim(a):
    a = list(a)
    while a and a[-1] == 0: a.pop()
    return a


def convolution(a, b, n, limit=None):
    if not a or not b: return []
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j] += x*y
    out = [x % n for x in out]
    return trim(out if limit is None else out[:limit])


def divide(a, b, n):
    a, b = trim([x%n for x in a]), trim([x%n for x in b])
    q = [0]*max(0,len(a)-len(b)+1)
    while len(a) >= len(b):
        shift, lead = len(a)-len(b), a[-1]
        q[shift] = lead
        for i,x in enumerate(b): a[shift+i] = (a[shift+i]-lead*x)%n
        a = trim(a)
    return trim(q), a


def inverse(f, precision, n):
    if not precision: return []
    out = [1]
    for k in range(1,precision):
        out.append(-sum(f[i]*out[k-i] for i in range(1,min(len(f),k+1)))%n)
    return trim(out)


def horner(f, x, n):
    out = 0
    for c in reversed(f): out = (out*x+c)%n
    return out


def run():
    before = sha256(SOURCE.read_bytes()).hexdigest()
    rng, counts = Random(2026120231), Counter()
    def equal(kind, got, expected, context=None):
        assert got == expected, (kind,context,got,expected)
        counts[kind] += 1
    moduli = (2,4,6,8,9,15,16,25,49,97,256,65535,65536,(1<<40)-1,1<<40)
    for n in moduli:
        kernel = PolynomialKernel(n)
        for la,lb in ((0,0),(0,9),(1,1),(4,16),(5,13),(8,8),(8,9),(17,19),(64,65),(127,96)):
            for variant in range(3):
                a = [rng.randrange(-n,2*n) for _ in range(la)] if variant==0 else [n-1 if variant==1 else 0]*la
                b = [rng.randrange(-n,2*n) for _ in range(lb)] if variant==0 else [n-1]*lb
                for limit in (None,0,1,7,33):
                    expected = convolution(a,b,n,limit)
                    for method in (kernel.multiply,kernel.multiply_kronecker,kernel.multiply_schoolbook):
                        equal("multiplication",method(a,b,limit),expected,(n,la,lb,variant,limit))
        for precision in (0,1,2,3,7,8,9,17,33,65,129):
            for length in (1,4,19,71):
                f = [1]+[rng.randrange(n) for _ in range(length-1)]
                equal("unit_series_inverse",kernel.inverse_series(f,precision),inverse(f,precision,n),
                      (n,precision,length))
        for degree in (0,1,4,5,16,33,65):
            for qlength in (0,1,2,7,17,40,67):
                b = [rng.randrange(n) for _ in range(degree)]+[1]
                a = [rng.randrange(n) for _ in range(degree+qlength)]+[0,0]
                equal("monic_division",kernel.monic_divmod(a,b),divide(a,b,n),(n,degree,qlength))
        for degree in (-1,0,1,7,30,80,150):
            f = [rng.randrange(n) for _ in range(degree+1)]
            for count in (0,1,2,3,5,11,17,33):
                for points in ([0]*count,[3*i for i in range(count)],
                               [rng.randrange(-n,2*n) for _ in range(count)]):
                    expected = [horner(f,x,n) for x in points]
                    equal("multipoint",kernel.multipoint(f,points),expected,(n,degree,count))
                    equal("explicit_tree",kernel.evaluate_tree(f,kernel.product_tree(points)),expected,
                          (n,degree,count))
    for n in range(2,513):
        for m in range(isqrt(n)+1):
            equal("factorial_residue",factorial_mod_batched(n,m),factorial(m)%n,(n,m))
        expected = gcd(n,factorial(isqrt(n)))
        equal("factorial_gcd",factorial_gcd(n),expected,n)
        d = recover_factor(n)
        composite = any(n%x==0 for x in range(2,isqrt(n)+1))
        assert (d is not None)==composite
        if d is not None: assert 1<d<n and n%d==0
        counts["general_recovery"] += 1
    primes = [p for p in range(2,98) if all(p%d for d in range(2,isqrt(p)+1))]
    for i,q in enumerate(primes):
        for p in primes[i:]:
            equal("semiprime_factor",semiprime_small_factor(p*q),q,(p,q))
            equal("semiprime_G",semiprime_pointwise(p*q),1+q,(p,q))
    examples=[]
    for n in (16,30,125,4913,9409,10403,47027,65536,1<<20):
        s=OperationCounts()
        d=recover_factor(n,stats=s)
        assert d is not None and 1<d<n and n%d==0
        examples.append({"N":n,"factorial_gcd":factorial_gcd(n),"proper_divisor":d,
                         "gcd_calls":s.gcd_calls,"leaf_expansions":s.backtracking_leaf_expansions})
        counts["prime_power_and_backtracking"] += 1
    assert any(x["leaf_expansions"] for x in examples)
    for n in (2,4,15,97,65536):
        for b in (0,1,2,3,7,16):
            for count in (0,1,3,7,17):
                expected=[]
                for k in range(count):
                    value=1
                    for integer in range(k*b+1,(k+1)*b+1): value=value*integer%n
                    expected.append(value)
                equal("complete_block_products",consecutive_block_products(n,b,count),expected,(n,b,count))
    # Precision/carry limits near the admitted application sizes.
    kernel=PolynomialKernel(1<<40)
    a=[(1<<40)-1]*1025
    equal("large_carry_and_truncation",kernel.multiply_kronecker(a,a,1025),
          convolution(a,a,1<<40,1025))
    for bad in (1,(1<<40)+1,True,2.0):
        try: PolynomialKernel(bad)
        except ValueError: counts["modulus_bounds"] += 1
        else: raise AssertionError(("accepted_bad_modulus",bad))
    assert sha256(SOURCE.read_bytes()).hexdigest()==before
    report={"status":"passed","no_timing_measurements":True,"source_sha256":before,
            "total_recorded_checks":sum(counts.values()),"checks":dict(counts),"examples":examples,
            "coverage":"Composite/even moduli, signed normalization, forced multiplication backends, truncation, Newton, monic division, odd/repeated-point trees, exact factorial tails, prime inputs, prime powers, gcd=N descent."}
    (HERE/"batch_independent_audit.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__=="__main__": run()
