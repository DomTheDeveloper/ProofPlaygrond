#!/usr/bin/env python3
"""Fixed bounded controls for equal-grid quotient propagation.

Author: Dom the Developer.
No target input or large-factor recovery workflow is provided. The finite
families use known small synthetic primes to check the exact step-count law.
"""
from pathlib import Path
from math import isqrt
import argparse
import hashlib
import json

HERE = Path(__file__).resolve().parent
DEFAULT_OUTPUT = HERE.parents[1] / 'artifacts/reverse-route-blocks/geometry/scan-geometry-results.json'


def ceildiv(x, d):
    return -((-x) // d)


def upper_grid(N, M, a, q):
    return a + M * ceildiv(N-a*q, M*q)


def lower_grid(M, b, z):
    return b + M * ((z-b)//M)


def is_prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x)+1))


def first_prime_above(x):
    y = x+1
    while not is_prime(y):
        y += 1
    return y


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=DEFAULT_OUTPUT)
    args = parser.parse_args()
    cases = terminals = nonterminals = negative_next = 0
    for N in range(1, 2049):
        for M in (1, 2, 4, 8, 16):
            for a in range(M):
                for q in range(1, isqrt(N)+1):
                    b = q % M
                    p = upper_grid(N, M, a, q)
                    assert p >= q > 0
                    assert N <= p*q < N+M*q
                    z = lower_grid(M, b, N//p)
                    if p*q == N:
                        assert z == q
                        terminals += 1
                    else:
                        assert (q-M)*p < N < q*p
                        assert q-M <= N//p < q
                        assert z == q-M
                        nonterminals += 1
                        negative_next += z <= 0
                    cases += 1

    families = []
    for m in range(4, 11):
        M = 1 << m
        q = first_prime_above(M*M//16)
        p = first_prime_above(M*M//2)
        assert M*M//16 < q < M*M//8
        assert M*M//2 < p < M*M
        assert p > 4*q
        N = p*q
        a, b = p % M, q % M
        q0 = lower_grid(M, b, isqrt(N))
        predicted_steps = (q0-q)//M
        assert predicted_steps >= M//16
        current, steps = q0, 0
        while current != q:
            P = upper_grid(N, M, a, current)
            assert P*current != N
            next_q = lower_grid(M, b, N//P)
            assert next_q == current-M
            current, steps = next_q, steps+1
        assert steps == predicted_steps
        assert upper_grid(N, M, a, q) == p
        families.append(dict(prefix_bits=m, grid_step=M, N=N, p=p, q=q,
            product_bits=N.bit_length(), start_q=q0, terminal_q=q,
            measured_nonterminal_steps=steps,
            exact_predicted_steps=predicted_steps,
            proved_family_lower_bound=M//16))

    N, M, a, b = 27641, 16, 3, 3
    c = (N-a*b)//M
    u0,u1,v0,v1 = 11,12,8,11
    points = []
    for u in range(u0,u1):
        v = (pow(a,-1,M)*(c-b*u)) % M
        if v0 <= v < v1:
            P,Q = a+M*u,b+M*v
            points.append(dict(u=u,v=v,P=P,Q=Q,product=P*Q,
                both_prime=is_prime(P) and is_prime(Q)))
    low = (a+M*u0)*(b+M*v0)
    high = (a+M*(u1-1))*(b+M*(v1-1))
    assert low <= N <= high
    assert points == [dict(u=11,v=10,P=179,Q=163,product=29177,both_prime=True)]
    assert all(x['product'] % (M*M) == N % (M*M) and x['product'] != N for x in points)
    assert 211*131 == N and 211 % M == 131 % M == 3

    result = dict(public_byline='Dom the Developer',
        verification_scope='Fixed small controls; no large target recovery',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        exhaustive_bounds=dict(N_min=1,N_max=2048,grid_steps=[1,2,4,8,16],
            all_residue_a=True,q_range='1 through floor(sqrt(N))'),
        checked_cases=cases,terminal_cases=terminals,
        nonterminal_cases=nonterminals,
        next_outside_positive_grid_cases=negative_next,
        all_verified=True,synthetic_prime_families=families,
        greedy_counterexample=dict(N=N,M=M,prefix_p=a,prefix_q=b,
            carry=c,block_equation='v=(5-u) mod 16',
            left_box=[u0,u1,v0,v1],product_interval=[low,high],
            compatible_points=points,actual_pair=[211,131],actual_blocks=[13,8],
            interpretation='Occupancy, primality, and corner-product overlap do not certify an exact factor branch. Fully stabilizing quotient bounds has a separate iteration cost.'))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['checked_cases','terminal_cases',
        'nonterminal_cases','all_verified']},indent=2))
    print(json.dumps(families,indent=2))


if __name__ == '__main__':
    main()
