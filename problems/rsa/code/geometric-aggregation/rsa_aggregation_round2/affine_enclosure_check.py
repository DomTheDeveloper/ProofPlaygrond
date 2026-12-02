"""Bounded exact public affine enclosures, by Dom the Developer.

No factor input, factor recovery, floating point or timings. This audits
a conservative instance of the proof's tangent/rounding error interval.
"""
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
import hashlib
import json
import random


def ceil(x):
    x = F(x)
    return -((-x.numerator)//x.denominator)


def nearest(n, denominator, weight):
    numerator = n*weight*weight
    low = isqrt(numerator//denominator)
    rounded = low + (4*numerator >= denominator*(2*low+1)**2)
    assert 4*numerator <= denominator*(2*rounded+1)**2
    if rounded:
        assert 4*numerator >= denominator*(2*rounded-1)**2
    return rounded if weight >= 0 else -rounded


def egcd(a, b):
    if not b:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x-(a//b)*y


def check(n, a0, b0, first, second, A, B, width):
    assert 2 <= n <= 2**40 and 1 <= A <= 12 and 1 <= B <= 12
    assert 1 <= a0 <= 1000 and 1 <= b0 <= 1000 and 1 <= width <= 50
    assert all(abs(x) <= 1000 for x in (*first, *second))
    denominator = a0*b0
    corners = [(a0+i*first[0]+j*second[0], b0+i*first[1]+j*second[1])
               for i in (0, A-1) for j in (0, B-1)]
    amin, bmin = min(a for a, _ in corners), min(b for _, b in corners)
    if min(amin, bmin) <= 0:
        return None
    weight_min = min(b0*a+a0*b for a, b in corners)
    delta_max = max(abs(b0*a-a0*b) for a, b in corners)
    lower_den = isqrt(n*weight_min*weight_min//denominator)+isqrt(4*n*amin*bmin)
    assert lower_den > 0
    curvature = F(n*delta_max*delta_max, denominator*lower_den)
    rho = F(A+B-1, 2)
    e_minus, e_plus = -rho, rho+curvature
    offset_min, offset_max = ceil(-e_plus), ceil(-e_minus)
    expanded = width+offset_max-offset_min
    intercept = nearest(n, denominator, 2*denominator)
    slope1 = nearest(n, denominator, b0*first[0]+a0*first[1])
    slope2 = nearest(n, denominator, b0*second[0]+a0*second[1])
    for i in range(A):
        for j in range(B):
            a, b = a0+i*first[0]+j*second[0], b0+i*first[1]+j*second[1]
            square = 4*n*a*b
            tangent_square = F(n*(b0*a+a0*b)**2, denominator)
            assert tangent_square-square == F(n*(b0*a-a0*b)**2, denominator)
            affine = intercept+slope1*i+slope2*j
            lower, upper = F(affine)-e_plus, F(affine)-e_minus
            assert upper >= 0 and square <= upper*upper
            assert lower <= 0 or square >= lower*lower
            root = isqrt(square)
            center = root+(root*root != square)
            replacement = affine+offset_min
            assert replacement <= center
            assert center+width-1 <= replacement+expanded-1
    return dict(points=A*B, width=width, expanded_width=expanded,
                determinant=first[0]*second[1]-first[1]*second[0],
                curvature_numerator=curvature.numerator,
                curvature_denominator=curvature.denominator,
                shape=[A,B], anchor=[a0,b0], N=n,
                first=list(first), second=list(second),
                affine_intercept=intercept, slopes=[slope1,slope2],
                offset_min=offset_min, offset_max=offset_max)


def main():
    rng = random.Random(2026120207)
    moduli = (2,15,77,143,225,1009,1000036000099,2**40)
    cases = []
    for _ in range(350):
        cases.append(('ordinary',rng.choice(moduli),rng.randrange(20,100),rng.randrange(20,100),
                      (1,0),(0,1),rng.randrange(1,13),rng.randrange(1,13),rng.randrange(1,51)))
    for _ in range(350):
        a0,b0 = rng.randrange(20,100),rng.randrange(20,100)
        cases.append(('signed_lattice',rng.choice(moduli),a0,b0,
                      (rng.randrange(-3,4),rng.randrange(-3,4)),
                      (rng.randrange(-3,4),rng.randrange(-3,4)),
                      rng.randrange(1,13),rng.randrange(1,13),rng.randrange(1,51)))
    for a0 in range(1,16):
        for b0 in range(1,16):
            if gcd(a0,b0) != 1:
                continue
            _,x,y = egcd(a0,b0)
            cases.append(('radial_unimodular',rng.choice(moduli),a0,b0,(a0,b0),(-y,x),
                          rng.randrange(1,13),rng.randrange(1,13),rng.randrange(1,51)))
    counts = dict(accepted_patches=0,excluded_nonpositive_patches=0,checked_points=0,
                  ordinary=0,signed_lattice=0,radial_unimodular=0,
                  max_window_inflation=0,singleton_patches=0)
    examples = []
    for kind,*args in cases:
        row = check(*args)
        if row is None:
            counts['excluded_nonpositive_patches'] += 1
            continue
        counts['accepted_patches'] += 1
        counts[kind] += 1
        counts['checked_points'] += row['points']
        counts['singleton_patches'] += row['points'] == 1
        counts['max_window_inflation'] = max(counts['max_window_inflation'],row['expanded_width']-row['width'])
        if sum(x['kind']==kind for x in examples) < 2:
            examples.append(dict(kind=kind,**row))
    source = Path(__file__).resolve()
    report = dict(author='Dom the Developer',date='2026-12-02',all_passed=True,
                  scope='Exact public affine enclosures and dense-window inclusion; no timings or factor recovery.',
                  caps=dict(N=2**40,A=12,B=12),counts=counts,examples=examples,
                  source_sha256=hashlib.sha256(source.read_bytes()).hexdigest())
    source.with_name('affine_enclosure_check_results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(all_passed=True,counts=counts,source_sha256=report['source_sha256'])))


if __name__ == '__main__':
    main()
