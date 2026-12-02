"""Independent bounded algebra/counter audit, by Dom the Developer.

No timing measurements, factor search, or generated-factor-data access.
The small-input oracle uses independent modular powers for every (i,j).
Large bounded cases use the direct scalar recurrence as a second oracle.
"""
from __future__ import annotations
from collections import Counter
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
import platform
import random
import sys

from rectangular_product import (
    RectangleCounts, OperationCounts, GeometricCounts, PolynomialKernel,
    rectangular_product, rectangular_value, streamed_rectangular_value,
    independent_rowwise_value, PochhammerCounts, _geometric_copies,
)

H = Path(__file__).resolve().parent


def independent_product(n, c, u, v, A, B):
    result = 1
    for i in range(A):
        for j in range(B):
            result = result * (1-c*pow(u,i,n)*pow(v,j,n)) % n
    return result


def independent_polynomial(n, u, v, A, B):
    coefficients = [1]
    for i in range(A):
        for j in range(B):
            root = pow(u,i,n)*pow(v,j,n) % n
            updated = [0]*(len(coefficients)+1)
            for k, value in enumerate(coefficients):
                updated[k] = (updated[k]+value) % n
                updated[k+1] = (updated[k+1]-root*value) % n
            coefficients = updated
    return coefficients


class TracedKernel(PolynomialKernel):
    def __init__(self, n, stats):
        super().__init__(n, stats)
        self.scalar_calls = 0

    def scalar_product(self, a, b):
        self.scalar_calls += 1
        return super().scalar_product(a,b)


def counted_check(n, c, u, v, A, B, expected):
    rc, kc, gc = RectangleCounts(), OperationCounts(), GeometricCounts()
    kernel = TracedKernel(n,kc)
    value = rectangular_product(kernel,c,u,v,A,B,stats=rc,geometric_stats=gc)
    assert value == expected
    local = sum(getattr(rc,name) for name in (
        'construction_coefficient_products','construction_power_products',
        'argument_coefficient_products','argument_power_products',
        'setup_power_products','full_block_output_products',
        'tail_initial_argument_products','tail_argument_products','tail_output_products'))
    geometric = sum(getattr(gc,name) for name in (
        'setup_modular_products','coefficient_weight_products','left_chirp_products',
        'convolution_chirp_products','output_chirp_products','output_weight_products'))
    assert kernel.scalar_calls == local+geometric
    assert kc.polynomial_multiplications == rc.construction_poly_multiplications+gc.convolution_calls
    assert kc.gcd_calls == 2
    assert rc.geometric_chunks <= 2
    assert rc.max_block_degree <= 1024
    assert rc.max_chunk_points+rc.max_block_degree <= 2048
    assert rc.tail_terms == rc.tail_output_products
    assert gc.output_values == rc.evaluated_full_blocks
    if A and B:
        a,b = sorted((A,B)); s=isqrt(b//a); t,r=divmod(b,s)
        assert rc.max_block_degree == a*s and rc.evaluated_full_blocks == t
        assert rc.tail_terms == a*r < a*s
        assert rc.geometric_chunks == (t+(2048-a*s)-1)//(2048-a*s)
    else:
        assert rc.empty_rectangles == 1 and kernel.scalar_calls == 0
    return {'rectangle_counts':rc.to_dict(),'kernel_counts':kc.to_dict(),
            'geometric_counts':gc.to_dict(),'traced_scalar_calls':kernel.scalar_calls}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    counts = Counter()
    # Exhaustive dimensions and c classes over ordinary composite rings.
    for n in [2,4,6,8,9,12,15,16,21,25,27,35,49]:
        units = [x for x in range(1,n) if gcd(x,n)==1]
        pairs = sorted(set([(1,1),(units[-1],units[0]),
                            (units[len(units)//2],units[-1])]))
        for u,v in pairs:
            for c in sorted(set([0,1,n//2,n-1])):
                for A in range(7):
                    for B in range(7):
                        expected = independent_product(n,c,u,v,A,B)
                        assert rectangular_value(n,c,u,v,A,B) == expected
                        assert streamed_rectangular_value(n,c,u,v,A,B) == expected
                        counts['exhaustive_product_cases'] += 1
                        counts['nonunit_c_cases'] += gcd(c,n)!=1
                        counts['empty_cases'] += A==0 or B==0
                        counts['repeated_axis_cases'] += u==1 or v==1 or u==v

    rng = random.Random(20261201)
    for index in range(300):
        n = rng.choice([18,24,32,45,64,81,100,121,143,225,256,899])
        units = [x for x in range(1,n) if gcd(x,n)==1]
        u,v = rng.choice(units),rng.choice(units)
        c = rng.randrange(-2*n,2*n+1)
        if index%2: u-=2*n
        if index%3: v+=3*n
        A,B = rng.randrange(21),rng.randrange(71)
        expected = independent_product(n,c,u,v,A,B)
        assert rectangular_value(n,c,u,v,A,B) == expected
        assert rectangular_value(n,c,v,u,B,A) == expected
        assert independent_rowwise_value(n,c,u,v,A,B) == expected
        counted_check(n,c,u,v,A,B,expected)
        counts['signed_random_cases'] += 1
        counts['axis_swap_checks'] += 1
        counts['counter_reconciliations'] += 1
        counts['independent_rowwise_small_checks'] += 1

    # Test construction coefficients, not only their eventual scalar product.
    for _ in range(120):
        n = rng.choice([8,15,21,35,49,81,143])
        units = [x for x in range(1,n) if gcd(x,n)==1]
        u,v = rng.choice(units),rng.choice(units)
        A,B = rng.randrange(1,8),rng.randrange(1,8)
        kernel = PolynomialKernel(n)
        seed, power_v = _geometric_copies(kernel,[1,n-1],v,B,None)
        poly, power_u = _geometric_copies(kernel,seed,u,A,None)
        assert seed == independent_polynomial(n,1,v,1,B)
        assert poly == independent_polynomial(n,u,v,A,B)
        assert power_v==pow(v,B,n) and power_u==pow(u,A,n)
        counts['construction_coefficient_checks'] += 1

    plan = json.loads((H/'rectangular_benchmark_plan.json').read_text())
    n,c,u,v = (plan[k] for k in ('modulus','c','u','v'))
    small_primes = [1000003,1000033]
    assert small_primes[0]*small_primes[1] == n
    for p in small_primes:
        assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
        assert p%5==3 and pow(c,(p-1)//2,p)==p-1
        assert gcd(u,p)==gcd(v,p)==1
    assert u==2**2 and v==3**2 and gcd(c,n)==1
    counts['benchmark_nondegeneracy_certificates'] = 2
    large_rows = []
    for A,B in plan['rectangles']:
        expected = streamed_rectangular_value(n,c,u,v,A,B)
        detail = counted_check(n,c,u,v,A,B,expected)
        rr,rk,rg,rp = RectangleCounts(),OperationCounts(),GeometricCounts(),PochhammerCounts()
        assert independent_rowwise_value(n,c,u,v,A,B,stats=rr,kernel_stats=rk,
                                         geometric_stats=rg,pochhammer_stats=rp)==expected
        assert rr.independent_row_calls==rp.calls==rg.calls==A
        assert rk.gcd_calls==A+2 and rr.independent_row_output_products==A
        assert rr.independent_row_argument_products==A-1
        assert rp.max_implicit_length==B
        detail['independent_rowwise_counts'] = {
            'rectangle_counts':rr.to_dict(),'kernel_counts':rk.to_dict(),
            'geometric_counts':rg.to_dict(),'pochhammer_counts':rp.to_dict()}
        assert gcd(expected,n)==1
        assert detail['geometric_counts']['trailing_zero_coefficients_removed']==0
        assert detail['geometric_counts']['constant_polynomial_shortcuts']==0
        large_rows.append({'A':A,'B':B,'factors':A*B,'result':expected,**detail})
        counts['large_bounded_cases'] += 1
        counts['counter_reconciliations'] += 1
        counts['independent_rowwise_large_checks'] += 1

    # Boundary cases with a highly composite modulus and nonunit c.
    for n,c,u,v,A,B in [(1<<40,1<<20,3,5,65,16131),
                        (1<<40,0,3,5,1,1<<20),
                        (35,5,1,1,1<<20,1),
                        (35,5,2,3,0,1<<20)]:
        expected = streamed_rectangular_value(n,c,u,v,A,B)
        counted_check(n,c,u,v,A,B,expected)
        if A<=1024:
            assert independent_rowwise_value(n,c,u,v,A,B)==expected
        counts['targeted_boundary_cases'] += 1
        counts['counter_reconciliations'] += 1

    invalid = [
        (1,1,1,1,1,1),((1<<40)+1,1,1,1,1,1),
        (35,1,5,2,1,1),(35,1,2,7,0,0),
        (35,1,2,3,-1,5),(35,1,2,3,5,-1),
        (35,1,2,3,0,(1<<20)+1),(35,1,2,3,1025,1024),
        (35,1,2,3,True,5),(35,1.0,2,3,1,1),
    ]
    for args in invalid:
        for call in (rectangular_value,streamed_rectangular_value,independent_rowwise_value):
            try: call(*args)
            except (ValueError,TypeError): counts['invalid_input_rejections'] += 1
            else: raise AssertionError(('accepted invalid input',args))

    paths = [H/'rectangular_product.py',H/'rectangular_audit.py',
             H/'rectangular_benchmark_plan.json',
             H.parent/'rsa_1024_validation'/'q_pochhammer.py',
             H.parent/'evaluator_batch'/'batch_kernel.py',
             H.parent/'evaluator_batch'/'geometric_batch.py']
    sources = {str(p.relative_to(H.parent)):sha(p) for p in paths}
    assert sources['evaluator_batch/batch_kernel.py']=='3ec33b67804ae981cb6ed32edf9fdabfb7b92478f87e2220eaaef7249406592e'
    assert sources['evaluator_batch/geometric_batch.py']=='0190827d24cdc3e629c184f178aca746b305a20476a5ed63ac954f8c2e449d7a'
    assert sources['rsa_1024_validation/q_pochhammer.py']=='4a2fa2657adbac2082b030f847d013e813495421cea18413a48867fc013c0067'
    report = {'author':'Dom the Developer','all_passed':True,
              'timings_collected':False,'scope':'Bounded scalar algebra only.',
              'python':sys.version,'platform':platform.platform(),
              'counts':dict(counts),'source_sha256':sources,'large_cases':large_rows}
    (H/'rectangular_audit_results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'all_passed':True,'counts':dict(counts),'source_sha256':sources}))


if __name__=='__main__':
    main()
