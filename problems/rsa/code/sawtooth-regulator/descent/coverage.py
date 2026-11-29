"""Integer-certified counting bound for one short fraction per uniform unit square."""
import json
from math import gcd, isqrt, prod
from pathlib import Path

from descent import small_primes


def quadratic_support(d, primes):
    return [p for p in primes if p==2 or pow(d,(p-1)//2,p) in (0,1)]


def exponent_below(numerator, denominator):
    power = denominator.bit_length()-numerator.bit_length()
    if power < 0:
        raise ValueError("upper bound exceeds one")
    while (numerator << power) >= denominator:
        power -= 1
        if power < 0:
            raise ValueError("upper bound exceeds one")
    while (numerator << (power+1)) < denominator:
        power += 1
    return power


def bound_for(n,b,primes,signs):
    # Each p,q factor exceeds b. Thus phi(n) > n*(b-1)^2/b^2.
    # Use 2^32 as common denominator and round every radical factor upward.
    h = isqrt(n)
    scale = 1 << 32
    numerator = 4*signs*h*b*b
    denominator = n*(b-1)**2
    for p in primes:
        upper = 1+isqrt(4*scale**2//p)
        numerator *= scale+upper
        denominator *= scale
    return dict(number_of_primes=len(primes),signs=signs,
                strict_upper_power_of_two=exponent_below(numerator,denominator))


def small_check(n,base):
    """Enumerate primitive fractions. Count true unit squares using the public n."""
    h = isqrt(n)
    primes = small_primes(base)
    squares = {x*x % n for x in range(1,n) if gcd(x,n)==1}
    examples = {1:set(),-1:set()}
    for v in range(1,h+1):
        if gcd(v,n)!=1:
            continue
        inverse = pow(v,-1,n)
        for u in range(1,h+1):
            if gcd(u,v*n)!=1:
                continue
            value = u*v
            for p in primes:
                while value%p==0:
                    value //= p
            if isqrt(value)**2 == value:
                for sign in examples:
                    r = sign*u*inverse % n
                    if r in squares:
                        examples[sign].add(r)
    # Check the enumerated union against the exact combinatorial count,
    # before any use of a bound for phi(n).
    count_limit = 0
    for mask in range(1<<len(primes)):
        a = prod(p for i,p in enumerate(primes) if mask & (1<<i))
        for left in range(1,a+1):
            if a%left==0:
                count_limit += 2*isqrt(h//left)*isqrt(h//(a//left))
    covered = len(set.union(*examples.values()))
    assert covered<=count_limit
    return dict(n=n,bound=base,unit_squares=len(squares),
                short_fractions_covered=covered,allocation_count_bound=count_limit)


def run(n,b=6500):
    primes = small_primes(b)
    assert gcd(n,prod(primes))==1
    fields = {m:quadratic_support(m*n,primes) for m in [1,29]}
    support_union = sorted(set().union(*fields.values()))
    cases = {"observed_trivial_class":bound_for(n,b,[],1),
             "field_m1":bound_for(n,b,fields[1],2),
             "field_m29":bound_for(n,b,fields[29],2),
             "union_support":bound_for(n,b,support_union,2),
             "all_base_primes":bound_for(n,b,primes,2)}
    return dict(n=str(n),bound=b,height=str(isqrt(n)),ceiling_denominator=2**32,
                cases=cases,exhaustive_crosschecks=[small_check(667,b) for b in [1,3,7,13]])


if __name__ == "__main__":
    path = Path(__file__).resolve().parent/"inputs.json"
    print(json.dumps(run(int(json.loads(path.read_text())["number15"])),indent=2))
