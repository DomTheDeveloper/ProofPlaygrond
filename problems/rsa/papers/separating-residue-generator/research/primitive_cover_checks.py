"""Exhaustive arithmetic checks for the primitive and denominator-phase coverage."""
import argparse
import json
from math import gcd, isqrt

from collision_generator import giant_step_count, primitive_b_range, primitive_trace_count
from generator_preprocess import generate


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def cover_checks(limit=157, max_r=60):
    primes = [p for p in range(2, limit+1) if is_prime(p)]
    total = balanced = strict_edge = 0
    for p in primes:
        for q in primes:
            if q <= p:
                continue
            n = p*q
            for r in range(1, max_r+1):
                if r*p < q:
                    continue
                total += 1
                balanced += q <= 2*p
                strict_edge += int(r*p == q)
                diff_limit = isqrt((n-1)//r)
                witness = False
                # Compute Dirichlet approximants independently of the public row selector.
                for b in range(1, 1 + isqrt(r*q//p)):
                    a = (2*b*p+q)//(2*q)
                    if a < 1 or a*b > r or r*(a*q-b*p)**2 >= n:
                        continue
                    d = gcd(a,b)
                    aa, bb = a//d, b//d
                    assert aa <= bb and gcd(aa,bb) == 1
                    for lower in (1+isqrt((n-1)//r), p):
                        rows=primitive_b_range(n,r,aa,lower,isqrt(n-1),diff_limit)
                        assert bb in rows
                    if q <= 2*p:
                        assert bb <= isqrt(2*r)
                    for m in (1,2,7):
                        center,count=primitive_trace_count(n,aa,bb,m,diff_limit)
                        assert 0 <= (aa*q+bb*p-center)//m < count
                        assert count <= giant_step_count(n,r,m,aa*bb)
                    witness = True
                    break
                if not witness:
                    raise AssertionError((p,q,r))
    return dict(prime_limit=limit, max_r=max_r, eligible_parameter_cases=total,
                balanced_parameter_cases=balanced, exact_eligibility_edges=strict_edge)


def driver_checks(limit=20_000):
    prime_count = 0
    composite_count = 0
    phases = {}
    for n in range(2,limit+1):
        prime = is_prime(n)
        for route in (False, True):
            result = generate(n, route=route, balanced_first=True)
            if prime:
                assert result["status"] == "prime"
            else:
                assert result["status"] == "factor"
                assert 1 < gcd(n, result["residue"]) == result["factor"] < n
                assert result["factor"]*result["cofactor"] == n
            if not route and "phases" in result:
                tag = f"{result['status']}_{len(result['phases'])}"
                phases.setdefault(tag, n)
        prime_count += prime
        composite_count += not prime
    return dict(limit=limit, primes=prime_count, composites=composite_count,
                route_modes_per_input=2, first_examples_by_phase_count=phases)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limit", type=int, default=20_000)
    args = cli.parse_args()
    print(json.dumps(dict(coverage=cover_checks(), driver=driver_checks(args.limit)), indent=2))
