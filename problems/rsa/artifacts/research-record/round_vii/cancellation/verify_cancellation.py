#!/usr/bin/env python3
"""Round VII: exact rational-affine boundary certificates.

Fixed synthetic integer counts, standard library only. No external input,
factor recovery, hidden-factor evaluator, network activity, or target modulus.
"""
from hashlib import sha256
from heapq import heappop, heappush
from math import gcd, isqrt
from pathlib import Path
import json
import platform
import time


def ceil_div(a, b):
    return -((-a) // b)


def floor_sum(n, m, a, b):
    """Exact sum of floor((a*i+b)/m), 0<=i<n, allowing signed a,b."""
    assert n >= 0 and m >= 1
    result = 0
    reciprocity_steps = 0
    while True:
        qa, a = divmod(a, m)
        qb, b = divmod(b, m)
        result += qa * n * (n - 1) // 2 + qb * n
        y = a * n + b
        if y < m:
            return result, reciprocity_steps
        n, b = divmod(y, m)
        m, a = a, m
        reciprocity_steps += 1


def affine_patch(n, a, b):
    """Sufficient exact affine-floor interval; parameters n,a,b are positive."""
    assert n >= 1 and a >= 1 and b >= 1
    c = isqrt(4 * a * b * n)
    discriminant = (c + 1) ** 2 - 4 * a * b * n - 4 * a
    if discriminant < 0:
        return None
    radius = isqrt(discriminant)
    lower = max(1, ceil_div(c + 1 - radius, 2 * a))
    upper = (c + 1 + radius) // (2 * a)
    if lower > upper:
        return None
    return lower, upper, a, b, c


def patch_sum(patch):
    lower, upper, a, b, c = patch
    return floor_sum(upper - lower + 1, b, -a, c - a * lower)


def hybrid_count(n, lo, hi, slopes):
    """Fixed-family diagnostic; every uncovered coordinate is charged explicitly."""
    patches = []
    for a, b in slopes:
        patch = affine_patch(n, a, b)
        if patch:
            left, right, aa, bb, c = patch
            left, right = max(lo, left), min(hi, right)
            if left <= right:
                patches.append((left, right, aa, bb, c))
    patches.sort()
    active, cursor, index = [], lo, 0
    total = covered = residual = used = euclid_steps = 0
    while cursor <= hi:
        while index < len(patches) and patches[index][0] <= cursor:
            left, right, a, b, c = patches[index]
            heappush(active, (-right, index))
            index += 1
        while active and -active[0][0] < cursor:
            heappop(active)
        if active:
            right = min(hi, -active[0][0])
            _, _, a, b, c = patches[active[0][1]]
            subtotal, steps = floor_sum(right - cursor + 1, b, -a, c - a * cursor)
            total += subtotal
            covered += right - cursor + 1
            used += 1
            euclid_steps += steps
            cursor = right + 1
        else:
            right = min(hi, patches[index][0] - 1) if index < len(patches) else hi
            total += sum(n // x for x in range(cursor, right + 1))
            residual += right - cursor + 1
            cursor = right + 1
    assert covered + residual == max(0, hi - lo + 1)
    return dict(total=total, accepted_candidate_patches=len(patches),
                chosen_patch_pieces=used, covered_coordinates=covered,
                residual_divisions=residual, euclidean_reciprocity_steps=euclid_steps)


def main():
    started = time.perf_counter()
    counts = dict(signed_affine_floor_sums=0, patch_parameter_triples=0,
                  nonempty_patches=0, certified_node_equalities=0,
                  exact_patch_sum_equalities=0, certificate_endpoint_checks=0,
                  restriction_closure_checks=0, hybrid_count_equalities=0,
                  central_band_width_certificates=0, large_constructed_certificates=0)
    maximum_floor_sum_steps = 0
    for n in range(21):
        for m in range(1, 13):
            for a in range(-12, 13):
                for b in range(-12, 13):
                    answer, steps = floor_sum(n, m, a, b)
                    assert answer == sum((a*i+b)//m for i in range(n))
                    maximum_floor_sum_steps = max(maximum_floor_sum_steps, steps)
                    counts['signed_affine_floor_sums'] += 1

    for n in range(1, 257):
        for a in range(1, 13):
            for b in range(1, 13):
                counts['patch_parameter_triples'] += 1
                patch = affine_patch(n, a, b)
                if patch is None:
                    continue
                lo, hi, _, _, c = patch
                counts['nonempty_patches'] += 1
                assert c*c <= 4*a*b*n < (c+1)**2
                for x in range(lo, hi+1):
                    gap_numerator = a*x*x-c*x+b*n
                    assert 0 <= gap_numerator < x
                    assert n//x == (c-a*x)//b
                    counts['certified_node_equalities'] += 1
                for x in (lo, hi):
                    assert a*x*x-(c+1)*x+b*n <= -1
                    counts['certificate_endpoint_checks'] += 1
                for x in (lo-1, hi+1):
                    if x >= 1:
                        assert a*x*x-(c+1)*x+b*n >= 0
                        counts['certificate_endpoint_checks'] += 1
                answer, _ = patch_sum(patch)
                assert answer == sum(n//x for x in range(lo, hi+1))
                counts['exact_patch_sum_equalities'] += 1
                mid = (lo+hi)//2
                for sublo, subhi in ((lo, mid), (mid, hi)):
                    answer, _ = patch_sum((sublo, subhi, a, b, c))
                    assert answer == sum(n//x for x in range(sublo, subhi+1))
                    counts['restriction_closure_checks'] += 1
                ceilroot = isqrt(n) + (isqrt(n)**2 < n)
                central_lo = max(lo, (ceilroot+1)//2)
                central_hi = min(hi, isqrt(4*n))
                if central_lo <= central_hi:
                    width = central_hi-central_lo
                    # Squared form of width^2 < 32*sqrt(n)/b.
                    assert (b*width*width)**2 < 1024*n
                    counts['central_band_width_certificates'] += 1

    slopes = [(a,b) for a in range(1,13) for b in range(1,13) if gcd(a,b)==1]
    for n in range(1, 257):
        for lo, hi in ((1,n), (max(1,isqrt(n)//2), 2*isqrt(n)+1)):
            result = hybrid_count(n, lo, hi, slopes)
            assert result['total'] == sum(n//x for x in range(lo,hi+1))
            counts['hybrid_count_equalities'] += 1

    diagnostics = []
    for n in (1000, 10000, 100000, 1000000, 100000000):
        ceilroot = isqrt(n) + (isqrt(n)**2 < n)
        lo, hi = (ceilroot+1)//2, isqrt(4*n)
        result = hybrid_count(n, lo, hi, slopes)
        assert result['total'] == sum(n//x for x in range(lo,hi+1))
        counts['hybrid_count_equalities'] += 1
        diagnostics.append(dict(n=n, lower=lo, upper=hi, candidate_slopes=len(slopes), **result))

    large = []
    for exponent in (16,32,64,128,256,512):
        s = 1 << exponent
        t = s*s+s+1
        n = t*t
        patch = affine_patch(n,1,1)
        assert patch == (t-s,t+s+1,1,1,2*t)
        answer, steps = patch_sum(patch)
        assert answer == (s+1)*(2*t-1)
        # Constant-size certificate checks replace impossible large enumeration.
        for x in (t-s,t+s+1):
            assert 0 <= n-(2*t-x)*x < x
        counts['large_constructed_certificates'] += 1
        large.append(dict(s_power_of_two=exponent, input_bits=n.bit_length(),
                          interval_term_count=str(2*s+2), sum_bits=answer.bit_length(),
                          sum_formula='(s+1)*(2*(s*s+s+1)-1)',
                          euclidean_reciprocity_steps=steps,
                          independent_full_enumeration=False,
                          endpoint_certificate_verified=True))

    result = dict(title='Round VII exact rational-affine hyperbola patches',
                  status='all exact assertions passed', scope='fixed synthetic counts only',
                  counts=counts, maximum_floor_sum_reciprocity_steps=maximum_floor_sum_steps,
                  bounded_coverage_diagnostics=diagnostics, large_constructed_examples=large,
                  python=platform.python_version(),
                  source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  elapsed_seconds=time.perf_counter()-started,
                  limitations=[
                      'Patch count and uncovered coordinates remain explicit costs.',
                      'No polynomial-size covering theorem for a general hyperbola is proved.',
                      'Large examples use exact endpoint certificates, not full enumeration.',
                      'No factor-recovery or hidden-factor evaluator is implemented.'
                  ])
    Path(__file__).with_name('results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
