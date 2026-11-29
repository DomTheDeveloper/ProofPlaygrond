"""Project independent odd-degree defining polynomials into one fixed quadratic ring."""
import json
from math import gcd, prod
from pathlib import Path
from random import Random

from descent import rough_part, small_primes


def integer_root(n, k):
    hi = 1 << ((n.bit_length() + k - 1)//k)
    lo = 0
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi**k == n else lo


def evaluate(coefficients, t):
    result = 0
    for c in reversed(coefficients):
        result = result*t+c
    return result


def quadratic_value(coefficients, t, d):
    a = b = 0
    for coefficient in reversed(coefficients):
        a,b = t*a+d*b+coefficient,a+t*b
    return a,b


def make_polynomial(d, degree, t, rng):
    # f(t)=d. Balanced base-t digits encode the even coefficients.
    remaining = (d-t**degree)//2
    digits = []
    for _ in range(degree-1):
        residue = remaining%t
        if 2*residue > t:
            residue -= t
        digits.append(residue)
        remaining = (remaining-residue)//t
    digits.append(remaining)
    if digits[0]%2 == 0:
        digits[0] += t
        digits[1] -= 1
    coefficients = [2*x for x in digits]+[1]
    # Add 2(T-t)g(T) with g(0) even to retain Eisenstein at 2.
    for i in range(degree-1):
        h = (2 if i == 0 else 1)*rng.randrange(-8,9)
        coefficients[i] -= 2*t*h
        coefficients[i+1] += 2*h
    assert coefficients[0]%4 == 2 and all(c%2==0 for c in coefficients[:-1])
    assert evaluate(coefficients,t)==d
    return coefficients


def run(n, bound=6500, samples=32, seed=6150226):
    rng = Random(seed)
    base = prod(small_primes(bound))
    groups = []
    factors = set()
    for degree in [3,5,7]:
        t0 = integer_root(n,degree) | 1
        cases = []
        for j in range(samples):
            t = t0+2*j
            coefficients = make_polynomial(n,degree,t,rng)
            derivative = evaluate([i*c for i,c in enumerate(coefficients) if i],t)
            common = gcd(derivative,n)
            if 1 < common < n:
                factors.add(common)
            a,b = quadratic_value(coefficients,t,n)
            assert a%n==0 and (b-derivative)%n==0
            # beta = b+(a/n)*sqrt(n); Norm(beta) = -Norm(f(t+sqrt(n)))/n.
            norm = b*b-n*(a//n)**2
            assert n*norm == n*b*b-a*a
            residual = rough_part(abs(norm),base)
            common_norm = gcd(norm,n)
            if 1 < common_norm < n:
                factors.add(common_norm)
            # A distinct Eisenstein polynomial with exactly the same projection.
            alternate = coefficients[:]
            for i,value in enumerate([t*t-n,-2*t,1]):
                alternate[i] += 4*value
            assert alternate[0]%4==2 and all(c%2==0 for c in alternate[:-1])
            assert evaluate(alternate,t)%n==0
            assert quadratic_value(alternate,t,n)==(a,b)
            cases.append(dict(t=str(t), unit_derivative=common==1, norm_bits=abs(norm).bit_length(),
                              rough_bits=residual.bit_length(), smooth=residual==1,
                              collision_verified=True))
        groups.append(dict(degree=degree,cases=cases))
    return dict(n=str(n),samples_per_degree=samples,bound=bound,seed=seed,
                factors=sorted(factors),groups=groups)


if __name__ == "__main__":
    path = Path(__file__).resolve().parent/"inputs.json"
    print(json.dumps(run(int(json.loads(path.read_text())["number15"])),indent=2))
