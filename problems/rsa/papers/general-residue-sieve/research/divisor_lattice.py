"""Test every divisor exponent of a public factored L by searching prime-power chains."""
import argparse
import json
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path
from time import perf_counter

try:
    from flint import fmpz
except ImportError:
    fmpz = int


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def solve(n, a, factors):
    """The supplied factorization is a promise: each key is prime, each valuation positive."""
    if n < 6 or any(r < 2 or v < 1 for r, v in factors.items()):
        raise ValueError("provide a semiprime and the prime-power factorization of L")
    a %= n
    divisor = gcd(n, a)
    calls = {"powers": 0, "gcds": 1}
    if divisor > 1:
        if divisor == n:
            return dict(status="nonunit_zero", calls=calls)
        return dict(status="base_factor", factor=divisor, calls=calls)
    L = prod(r**v for r, v in factors.items())
    base, modulus = fmpz(a), fmpz(n)
    def power(e):
        calls["powers"] += 1
        return int(pow(base, e, modulus))
    def extract(value):
        calls["gcds"] += 1
        return gcd(value-1, n)
    terminal = power(L)
    if terminal != 1:
        d = extract(terminal)
        if d > 1:
            return dict(status="split_terminal", factor=d, exponent=L, residue=terminal-1, calls=calls)
        return dict(status="neither_order_divides", calls=calls)
    for r, v in sorted(factors.items()):
        low, high = 0, v+1
        first_false = None
        while high-low > 1:
            mid = (low+high)//2
            value = power(L//r**mid)
            if value == 1:
                low = mid
            else:
                high = mid
                first_false = value
        if high <= v:
            d = extract(first_false)
            if d != 1:
                return dict(status="split_projection", factor=d, exponent=L//r**high,
                            prime_axis=r, removed=high, residue=first_false-1, calls=calls)
    return dict(status="equal_local_orders", calls=calls)


def success_rate(p, q, factors):
    """Retrospective exact probability for uniformly random units under the prime promise."""
    L = prod(r**v for r,v in factors.items())
    m, n = p-1, q-1
    A, B = gcd(L,m), gcd(L,n)
    c, collision = gcd(A,B), 1
    for r in factors:
        w = 0
        while c % r == 0:
            c //= r
            w += 1
        collision *= 1+(r-1)**2*((r**(2*w)-1)//(r*r-1))
    assert c == 1
    return Fraction(A*n+B*m-A*B-collision, m*n)


def divisors(factors):
    ds = [1]
    for r, v in factors.items():
        ds = [d*r**i for d in ds for i in range(v+1)]
    return ds


def selfcheck():
    primes = [p for p in range(3,44) if prime(p)]
    envelopes = [{}, {2:1}, {3:2}, {2:5}, {2:4,3:3,7:1}, {2:3,3:1,5:1,7:1}]
    count = covered = checks = 0
    for i,p in enumerate(primes):
        for q in primes[i+1:]:
            n = p*q
            for f in envelopes:
                ds = divisors(f)
                hits = total = 0
                for a in range(1,n):
                    if gcd(a,n)!=1:
                        continue
                    expected = any(1 < gcd(pow(a,e,n)-1,n) < n for e in ds)
                    out = solve(n,a,f)
                    assert ("factor" in out) == expected
                    if expected:
                        assert out["factor"] in (p,q) and gcd(out["residue"],n)==out["factor"]
                        hits += 1
                    total += 1
                rate = success_rate(p,q,f)
                assert rate==Fraction(hits,total)
                L=max(ds)
                u=max(Fraction(gcd(L,d),d) for d in [p-1,q-1])
                assert 3*u/4 <= rate <= 2*u
                if n != 15:
                    assert rate >= 5*u/6
                if L%(p-1) and L%(q-1):
                    assert rate>=u
                count += total; covered += hits; checks += 1
    assert success_rate(3,5,{2:1})==Fraction(3,4)
    assert success_rate(3,7,{2:1})==Fraction(5,6)
    return dict(unit_comparisons=count,positive_witnesses=covered,probability_envelopes=checks,
                sharp_uniform_unit_case=dict(N=15,L=2,hits=6,unit_count=8),
                sharp_secondary_case=dict(N=21,L=2,hits=10,unit_count=12))


def large():
    # The budget and fixed base cover a public catalog; factor labels are only used after solving.
    large_exponents = [1279,2203,2281,3217,4253,4423,9689,9941,11213,19937,21701,23209]
    f = {r:10 for r in range(2,100) if prime(r)}
    f.update({r:1 for r in large_exponents})
    L = prod(r**v for r,v in f.items())
    rows=[]
    for i,j in [(1279,2203),(4253,4423),(9689,9941),(21701,23209)]:
        p,q = 2**i-1,2**j-1
        n=p*q
        t=perf_counter()
        out=solve(n,2,f)
        elapsed=perf_counter()-t
        assert out["status"]=="split_projection" and out["factor"] in (p,q)
        assert pow(2,L,n)==1 and gcd(out["residue"],n)==out["factor"]
        rows.append(dict(mersenne_exponents=[i,j],bits=n.bit_length(),seconds=elapsed,
                         output={k:(hex(v) if isinstance(v,int) and v.bit_length()>120 else v) for k,v in out.items()}))
    return dict(factored_envelope=f,envelope_bits=L.bit_length(),
                number_of_divisors=prod(v+1 for v in f.values()),base=2,rows=rows)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--audit",action="store_true")
    cli.add_argument("--large",action="store_true")
    cli.add_argument("--N",type=lambda x:int(x,0))
    cli.add_argument("--base",type=int,default=2)
    cli.add_argument("--envelope",nargs="*",default=[],help="supplied prime:positive-exponent pairs (factorization assumed)")
    args=cli.parse_args()
    if args.audit: ans=selfcheck()
    elif args.large: ans=large()
    elif args.N:
        f={}
        for x in args.envelope:
            r,v=map(int,x.split(":"))
            if r in f: cli.error("duplicate prime axis")
            f[r]=v
        ans=solve(args.N,args.base,f)
    else: cli.error("specify --N, --audit or --large")
    print(json.dumps(ans,indent=2))
