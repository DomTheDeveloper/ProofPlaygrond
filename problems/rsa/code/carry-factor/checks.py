"""Independent finite checks of the identities, counts, and fixed-signature family."""
import csv
from collections import Counter
from math import isqrt
from pathlib import Path

from carry_math import BalancedDivisors, carryless, column_mask, exact_mean, factor_polynomial, remainder

ROOT = Path(__file__).resolve().parent


def enumerate_means():
    for d in range(1, 10):
        words = list(range((1 << d) + 1, 1 << (d + 1), 2))
        multiplicity = Counter(carryless(a, b) for a in words for b in words)
        assert sum(x*x for x in multiplicity.values()) == len(words)**2 * exact_mean(d)
        if d <= 6:
            for f, count in multiplicity.items():
                actual = list(BalancedDivisors(f, d).values())
                expected = [a for a in words if remainder(f, a) == 0]
                assert set(actual) == set(expected) and len(actual) == count
        print('degree',d,'ordered products',len(words)**2,'mean',exact_mean(d))


def test_polynomial_factoring():
    for f in range(1, 1 << 11):
        product = 1
        for p, multiplicity in factor_polynomial(f):
            assert all(remainder(p,r) for r in range(2,1 << ((p.bit_length()-1)//2+1)))
            for _ in range(multiplicity):
                product = carryless(product,p)
        assert product == f


def block_low(r, payload):
    T = 16**r
    K = sum(((payload >> j) & 1) << (4*j) for j in range(r))
    U, V = 3*K, T - 1 - 9*K
    return T, K, 1+T*U, 3+T*V


def test_blocks():
    for r in range(1,13):
        tags = set()
        for payload in range(1 << r):
            T,K,p,q = block_low(r,payload)
            n = p*q
            assert n % (T*T) == 3+T*(T-1)
            tag = (n ^ carryless(p,q)) % (T*T)
            assert tag == 12*T*K
            tags.add(tag)
        assert len(tags)==2**r


def proven_prime_in_interval(start, end, residue, modulus, primes):
    first = start + (residue-start) % modulus
    for x in range(first,end,modulus):
        if all(x % p for p in primes if p*p <= x):
            return x
    raise ValueError('finite interval exhausted')


def prime_examples():
    w,r,s=40,3,8
    limit=1 << (w//2)
    sieve=bytearray(b'\1')*(limit+1)
    sieve[:2]=b'\0\0'
    for i in range(2,isqrt(limit)+1):
        if sieve[i]:
            sieve[i*i::i]=bytes((limit-i*i)//i+1)
    primes=[i for i,yes in enumerate(sieve) if yes]
    p_start,q_start=7*(1<<(w-3)),3*(1<<(w-2))
    size=1<<(w-s)
    with (ROOT/'equal-ends.csv').open('w') as f:
        out=csv.writer(f)
        out.writerow(['payload','p','q','N','top6','low24_hex','carry_low24_hex'])
        for payload in range(1<<r):
            T,K,p_res,q_res=block_low(r,payload)
            p=proven_prime_in_interval(p_start,p_start+size,p_res,T*T,primes)
            q=proven_prime_in_interval(q_start,q_start+size,q_res,T*T,primes)
            n=p*q
            tag=column_mask(p,q)%(T*T)
            assert n.bit_length()==2*w and n>>(2*w-(s-2))==42
            assert n%(T*T)==3+T*(T-1) and tag==12*T*K
            out.writerow([f'{payload:03b}',p,q,n,42,f'{n%(T*T):06x}',f'{tag:06x}'])


if __name__=='__main__':
    test_polynomial_factoring()
    enumerate_means()
    test_blocks()
    prime_examples()
    print('Verified 2047 nonzero binary polynomials, 8190 residue payloads, and eight prime pairs by exhaustive trial division.')
