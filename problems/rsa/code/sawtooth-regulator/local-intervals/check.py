"""Independent period, direct square enumeration, and small-case cross-checks."""

from collections import Counter
from math import gcd, isqrt
import json
from center import center, primes_through, schedule, search
from norm3 import factors_from_pair, interval, sixth_root, slopes, tangent_window


def full_period(d):
    root = isqrt(d)
    p, q, a = 0, 1, root
    norms = []
    while True:
        p = a*q-p
        q = (d-p*p)//q
        a = (root+p)//q
        norms.append(q)
        if a == 2*root:
            break
    assert len(norms) % 2 == 0
    return len(norms), norms[len(norms)//2-1]


def check_centers():
    primes = [p for p in primes_through(293) if p > 30]
    total, split, trivial, equations, products, timeout = 0, 0, 0, 0, 0, 0
    first_split = Counter()
    for r in primes:
        if r % 4 != 1:
            continue
        for b in primes:
            if b % 4 != 3:
                continue
            n = r*b
            products += 1
            results = {}
            for prime, helper, m in schedule(97):
                if gcd(n, m) > 1:
                    continue
                row = center(n, m)
                length, reference = full_period(m*n)
                assert 2*row['steps'] == length and row['central_norm'] == reference
                total += 1
                results[m] = row['status']
                if row['status'] == 'split':
                    assert row['divisor'] in (r, b)
                    split += 1
                    continue
                trivial += 1
                assert reference > 1 and m % reference == 0
                assert pow(reference, (r-1)//2, r) == 1
                if helper is not None:
                    assert reference != helper
                if helper is None or reference == prime or results[helper] == 'trivial center':
                    assert pow(prime, (r-1)//2, r) == 1
                    equations += 1
            result = search(n, 97)
            assert sorted(result['factors']) == sorted((r,b))
            assert all(pow(t, (r-1)//2, r) == 1 for t in result['residues'])
            first_split[len(result['history'])] += 1
            timeout_result = search(n, 7, budget=0)
            assert not timeout_result['residues'] and not timeout_result['factors']
            timeout += 1
    return dict(products=products, completed_fields=total, split=split, trivial=trivial,
                individual_character_checks=equations, zero_budget_checks=timeout, first_hit=first_split)


def check_norms():
    primes = primes_through(499)
    counts = Counter()
    windows, tangent_windows, nonempty, max_levels = 0, 0, 0, 0
    example = None
    all_slopes = list(slopes(12))
    for i, p in enumerate(primes):
        for q in primes[:i]:
            n = p*q
            if n % 12 != 11 or n < 64:
                continue
            r = p if p % 4 == 1 else q
            last = isqrt(n//2)
            points = []
            for y in range(isqrt(n//3)+1, last+1):
                square = 3*y*y - n
                x = isqrt(square)
                if x*x == square:
                    points.append((x,y))
            assert len(points) == (2 if r % 12 == 1 else 0)
            counts[len(points)] += 1
            if points:
                factors = factors_from_pair(n, points)
                assert factors == sorted((p,q))
                if example is None and n > 500 and min(p,q)>10 and n % 24 == 11:
                    example = dict(n=n, points=points, roots=[x*pow(y,-1,n)%n for x,y in points], factors=factors)
            radius = sixth_root(n)
            for left in range(1, last+1, 2*radius+1):
                right = min(left+2*radius, last)
                observed, tests = interval(n, left, right, radius)
                assert sorted(observed) == sorted(a for a in points if left <= a[0] <= right)
                windows += 1
                nonempty += int(bool(observed))
                max_levels = max(max_levels, tests)
            for u,v in all_slopes:
                left, right, observed = tangent_window(n, u, v, 3)
                expected = [a for a in points if left <= a[0] <= right]
                assert sorted(observed) == sorted(expected)
                tangent_windows += 1
    return dict(representatives=counts, local_windows=windows, positive_windows=nonempty,
                maximum_levels=max_levels, rational_tangent_windows=tangent_windows, example=example)


if __name__ == '__main__':
    print(json.dumps(dict(centers=check_centers(), fixed_field=check_norms()), indent=2))
