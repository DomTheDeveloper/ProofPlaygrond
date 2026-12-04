"""Compute exact bounded-window power-sieve probabilities using factor labels for auditing only."""
import json
from fractions import Fraction
from math import gcd, isqrt, lcm
from pathlib import Path
from random import Random
from time import perf_counter

from orbit_sieve import factor
ROOT = Path(__file__).resolve().parent


def primes_through(n):
    flags = bytearray([1])*(n+1)
    flags[0:2] = b'\0\0'
    for i in range(2, isqrt(n)+1):
        if flags[i]:
            flags[i*i::i] = bytes((n-i*i)//i+1)
    return [i for i in range(2,n+1) if flags[i]]


def bounded_divisor_totients(m, limit, primes):
    """Pairs (d, phi(d)) for all divisors of m no greater than limit."""
    data = [(1,1)]
    for r in primes:
        if r>limit or r>m: break
        if m%r: continue
        prev = data[:]
        v,phi = 1,1
        while v<=limit//r and m%r==0:
            m//=r
            v*=r
            phi=(r-1) if v==r else phi*r
            data.extend((d*v, f*phi) for d,f in prev if d<=limit//v)
    return dict(data)


def law(p, q, limit, preconditioner, primes):
    m = (p-1)//gcd(p-1,preconditioner)
    n = (q-1)//gcd(q-1,preconditioner)
    dp = bounded_divisor_totients(m, limit, primes)
    dq = bounded_divisor_totients(n, limit, primes)
    a, b = sum(dp.values()), sum(dq.values())
    c = sum(phi**2 for d,phi in dp.items() if d in dq)
    return Fraction(a*n+b*m-a*b-c, m*n)


def floor_log2(frac):
    if frac == 0: return None
    a,b = frac.numerator,frac.denominator
    f = a.bit_length()-b.bit_length()
    if (a < b<<f) if f>=0 else (a<<(-f) < b): f-=1
    return f


def encoded(v):
    return dict(numerator=hex(v.numerator),denominator=hex(v.denominator),floor_log2=floor_log2(v))


def evaluate(control_file):
    inputs = json.loads(control_file.read_text())
    width = 1024
    ds = primes_through(width*width)
    K = lcm(*range(1,4097))
    rows = []
    for r in inputs:
        q,p=sorted(int(i,16) for i in r["labels"])
        n=p*q
        assert n==int(r["N"],16)
        # A convenient bound on the collision probability of equal unprojected periods.
        h=gcd(p-1,q-1)
        miss_bound=Fraction(h*h,2*(p-1)*(q-1))
        rows.append(dict(bits=n.bit_length(),rep=r["rep"],gcd_predecessors_hex=hex(h),
                         full_window_miss_upper=encoded(miss_bound),
                         bounded_success=encoded(law(q,p,width*width,1,ds)),
                         preconditioned_success=encoded(law(q,p,width*width,K,ds))))
    return dict(width=width,exponent_bound=width*width,preconditioner_lcm_through=4096,rows=rows)


def check():
    ps=primes_through(120)
    checked=0
    for p in (3,5,7,11):
        for q in (13,17,19):
            for k in (1,2,6,12):
                for cap in (1,3,9,16):
                    n=p*q
                    units=[a for a in range(1,n) if gcd(n,a)==1]
                    actual=sum(any(1<gcd(pow(a,k*d,n)-1,n)<n for d in range(1,cap+1)) for a in units)
                    assert law(p,q,cap,k,ps) == Fraction(actual,len(units))
                    checked+=1
    return checked


if __name__=="__main__":
    print("finite group-law checks",check())
    (ROOT/"orbit_law_results.json").write_text(json.dumps(evaluate(ROOT/"orbit_controls.json"),indent=2)+"\n")
