"""Exhaust the guaranteed prime family and independently check its rational decoder."""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import gcd, isqrt
from fraction_selector import nearest_bounded, parameters, select


def decoder_control():
    checked = 0
    for v in range(1,31):
        for u in range(3*v+1):
            for cap in range(1,14):
                b,a = nearest_bounded(u,v,cap)
                best = Fraction(u,v).limit_denominator(cap)
                if abs(Fraction(b,a)-Fraction(u,v)) != abs(best-Fraction(u,v)):
                    raise AssertionError((u,v,cap,b,a))
                checked += 1
    print(f"decoder rational triples={checked}")


def primes_to(bound):
    table = bytearray([1])*(bound+1)
    table[:2] = bytes(2)
    for p in range(2,isqrt(bound)+1):
        if table[p]:
            count=(bound-p*p)//p+1
            table[p*p::p]=bytes(count)
    return [i for i,flag in enumerate(table) if flag]


def census(k):
    q0,cap,_,_ = parameters(1<<(k-1))
    width = q0//(32*cap*cap)
    height = isqrt(q0//cap)
    primes = primes_to(2*q0)
    q_slice=primes[bisect_right(primes,q0):bisect_right(primes,q0+width)]
    available = realized = products = 0
    multipliers = set()
    sample = None
    for a in range(cap//2+1,cap+1):
        for b in range((5*a+3)//4,3*a//2+1):
            if gcd(a,b) != 1:
                continue
            available += 1
            count = 0
            for q in q_slice:
                first = b*q//a
                for i in range(bisect_left(primes,first),bisect_left(primes,first+height)):
                    p = primes[i]
                    n = p*q
                    hit = select(n)
                    if n.bit_length()!=k or (hit["a"],hit["b"])!=(a,b) or hit["factors"]!=[q,p]:
                        raise AssertionError((n,a,b,q,p,hit))
                    count += 1
                    if sample is None and b%2 and a>1:
                        sample=(n,hit)
            if count:
                realized += 1
                multipliers.add(a*b)
                products += count
    print(f"{k=} {cap=} W={width} H={height} {products=} labels={realized}/{available} multipliers={len(multipliers)}")
    if k==42:
        print("example",sample)


if __name__ == "__main__":
    decoder_control()
    for k in (32,36,40,42,44):
        census(k)
