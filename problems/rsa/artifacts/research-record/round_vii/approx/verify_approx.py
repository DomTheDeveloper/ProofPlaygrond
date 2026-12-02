#!/usr/bin/env python3
"""Round VII bounded synthetic threshold-count checks. Standard library only.

Coordinates are fixed, rational and supplied. No factor-recovery routine,
unknown target input, network calls, or hidden-coordinate evaluator.
"""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import hashlib
import json
import platform
import time


def add(a, b):
    out = [F(0)] * max(len(a), len(b))
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    return out


def scale(a, x):
    return [x*y for y in a]


def multiply(a, b):
    out = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def evaluate(poly, x):
    out = F(0)
    for coefficient in reversed(poly):
        out = out*x + coefficient
    return out


def legendre_values(x, k):
    vals = [F(1)]
    if k:
        vals.append(x)
    for j in range(1, k):
        vals.append(((2*j+1)*x*vals[-1]-j*vals[-2])/(j+1))
    return vals


def coefficients(gamma, k):
    t = (1-gamma)/(1+gamma)
    g = [-(1+gamma*gamma)/(1+gamma)**2, F(0), 2/(1+gamma)**2]
    qs = [[F(1)]]
    if k:
        qs.append(g)
    for j in range(1, k):
        qs.append(add(scale(multiply(g, qs[-1]), F(2*j+1,j+1)),
                      scale(qs[-2], -F(j,j+1)*t*t)))
    summed = [F(0)]
    for j, poly in enumerate(qs):
        summed = add(summed, scale(poly, (-1)**j/(1+gamma)))
    result = [F(1,2)] + summed
    return result, qs


def choose_k(count, gamma):
    t = (1-gamma)/(1+gamma)
    k, power = 0, t
    while 2*count*power > gamma:
        k += 1
        power *= t
    return k


def majority_degree(count, gamma):
    base_num = gamma.denominator**2-gamma.numerator**2
    base_den = gamma.denominator**2
    def ok(n):
        return 16*count**2*pow(base_num,n) <= pow(base_den,n)
    hi = 1
    while not ok(hi):
        hi = 2*hi+1
    lo = 0
    # Search odd degrees 2*j+1.
    upper = (hi-1)//2
    while lo < upper:
        mid = (lo+upper)//2
        if ok(2*mid+1):
            upper = mid
        else:
            lo = mid+1
    return 2*lo+1


def nearest_integer(x):
    y = x+F(1,2)
    return y.numerator//y.denominator


def main():
    started = time.perf_counter()
    counts = dict(coefficient_constructions=0, coefficient_denominator_checks=0,
                  pointwise_recurrence_checks=0, pointwise_error_checks=0,
                  aggregate_count_checks=0, raw_noise_checks=0,
                  feature_noise_checks=0, degree_comparisons=0)
    examples = []
    for gamma in (F(1,2), F(1,3), F(1,4), F(1,8), F(3,4)):
        for count in (8, 32, 128):
            k = choose_k(count,gamma)
            poly, qs = coefficients(gamma,k)
            counts['coefficient_constructions'] += 1
            t = (1-gamma)/(1+gamma)
            error_bound = t**(k+1)/(2*gamma)
            assert count*error_bound <= F(1,4)
            coefficient_norm = sum(map(abs,poly[1:]))
            assert coefficient_norm <= F(7**(k+1)-1,6)
            a,b = gamma.numerator,gamma.denominator
            d=(a+b)**2
            for j,qpoly in enumerate(qs):
                for c in qpoly:
                    assert (d**j*factorial(j)) % c.denominator == 0
                    counts['coefficient_denominator_checks'] += 1
            coords=[(-1 if i%3==0 else 1)*(gamma+(1-gamma)*F(i+1,count+1))
                    for i in range(count)]
            feature_sums=[F(0)]*(k+1)
            direct_sum=F(0)
            for z in coords + [-F(1),-gamma,gamma,F(1)]:
                x=(2*z*z-1-gamma*gamma)/(1-gamma*gamma)
                vals=legendre_values(x,k)
                direct=F(1,2)+z/(1+gamma)*sum(((-t)**j*v for j,v in enumerate(vals)),F(0))
                assert direct==evaluate(poly,z)
                counts['pointwise_recurrence_checks']+=1
                assert abs(direct-int(z>0)) <= error_bound
                counts['pointwise_error_checks']+=1
            for z in coords:
                x=(2*z*z-1-gamma*gamma)/(1-gamma*gamma)
                vals=legendre_values(x,k)
                for j,v in enumerate(vals):
                    feature_sums[j]+=z*v
                direct_sum+=evaluate(poly,z)
            moments=[sum((z**j for z in coords),F(0))/count for j in range(len(poly))]
            by_raw=count*sum((c*m for c,m in zip(poly,moments)),F(0))
            features=[x/count for x in feature_sums]
            by_features=F(count,2)+F(count,1)/(1+gamma)*sum(((-t)**j*x for j,x in enumerate(features)),F(0))
            assert direct_sum==by_raw==by_features
            target=sum(z>0 for z in coords)
            assert nearest_integer(direct_sum)==target
            counts['aggregate_count_checks']+=1
            raw_delta=F(1,8*count)/coefficient_norm
            raw_perturbed=[moments[0]]+[m+raw_delta*(1 if c>0 else -1 if c<0 else 0)
                                       for c,m in zip(poly[1:],moments[1:])]
            noisy_raw=count*sum((c*m for c,m in zip(poly,raw_perturbed)),F(0))
            assert noisy_raw-by_raw==F(1,8)
            assert nearest_integer(noisy_raw)==target
            counts['raw_noise_checks']+=1
            feature_delta=gamma/(4*count)
            noisy_features=[x+feature_delta*(-1)**j for j,x in enumerate(features)]
            noisy_total=F(count,2)+F(count,1)/(1+gamma)*sum(((-t)**j*x for j,x in enumerate(noisy_features)),F(0))
            assert 0<=noisy_total-by_features<=F(1,8)
            assert nearest_integer(noisy_total)==target
            counts['feature_noise_checks']+=1

    # Exactly the distinct 1024-node synthetic support from Round VI.
    count,gamma=1024,F(1,2)
    coords=[(-1 if i<341 else 1)*F(2049+i,4096) for i in range(count)]
    k=choose_k(count,gamma)
    poly,qs=coefficients(gamma,k)
    t=(1-gamma)/(1+gamma)
    moments=[sum((z**j for z in coords),F(0))/count for j in range(len(poly))]
    by_moments=count*sum((c*m for c,m in zip(poly,moments)),F(0))
    by_direct=sum((evaluate(poly,z) for z in coords),F(0))
    assert by_moments==by_direct
    feature_moments=[]
    for j in range(k+1):
        feature_moments.append(sum((z*evaluate(qs[j],z)/t**j for z in coords),F(0))/count)
    by_features=F(count,2)+F(count,1)/(1+gamma)*sum(((-t)**j*m for j,m in enumerate(feature_moments)),F(0))
    assert by_features==by_moments
    target=sum(z>0 for z in coords)
    assert nearest_integer(by_moments)==target==683
    error=abs(by_moments-target)
    error_bound=count*t**(k+1)/(2*gamma)
    assert error<=error_bound<=F(1,4)
    norm=sum(map(abs,poly[1:]))
    raw_delta=F(1,8*count)/norm
    noisy=by_moments+F(1,8)
    assert nearest_integer(noisy)==target
    feature_delta=gamma/(4*count)
    feature_noise=F(count,1)/(1+gamma)*feature_delta*sum((t**j for j in range(k+1)),F(0))
    assert feature_noise<=F(1,8)
    assert nearest_integer(by_moments+feature_noise)==target
    counts['aggregate_count_checks']+=1
    counts['raw_noise_checks']+=1
    counts['feature_noise_checks']+=1
    examples.append(dict(count=count,gamma=str(gamma),K=k,degree=2*k+1,
                         nonconstant_terms=sum(c!=0 for c in poly[1:]),
                         exact_count=target,old_certified_degree=majority_degree(count,gamma),
                         actual_count_error=str(error),actual_count_error_float=float(error),
                         certified_count_error=str(error_bound),
                         coefficient_l1_norm=str(norm),raw_moment_noise=str(raw_delta),
                         feature_moment_noise=str(feature_delta),
                         maximum_coefficient_bits=max(max(abs(c.numerator).bit_length(),c.denominator.bit_length()) for c in poly)))

    comparison=[]
    for count in (64,1024,1048576):
        for gamma in (F(1,2),F(1,4),F(1,8),F(1,16),F(1,32)):
            k=choose_k(count,gamma)
            old=majority_degree(count,gamma)
            comparison.append(dict(count=count,gamma=str(gamma),round_vi_degree=old,
                                   round_vii_degree=2*k+1,K=k))
            counts['degree_comparisons']+=1

    result=dict(status='all exact assertions passed',counts=counts,
                examples=examples,degree_comparison=comparison,
                scope='Fixed supplied finite rational coordinates; no unknown-target recovery.',
                python=platform.python_version(),
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                elapsed_seconds=time.perf_counter()-started)
    Path(__file__).with_name('results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
