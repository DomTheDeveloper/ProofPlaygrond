"""Replay fixed complete-window checks and algebraic routing identities."""
from collections import Counter
from itertools import combinations
import json
from math import gcd, isqrt

from collision_generator import compressed_cross_residues, harvey_window


def primes_below(bound):
    return [n for n in range(3, bound, 2)
            if all(n % d for d in range(3, isqrt(n)+1, 2))]


def complete_census():
    primes = primes_below(400)
    result = {}
    for name, route in (("original", False), ("routed", True)):
        methods, costs = Counter(), Counter()
        prime_statuses = Counter()
        for p,q in combinations(primes, 2):
            if p*8 < q:
                continue
            record = harvey_window(p*q, 8, 4, route=route)
            assert {record['factor'], record['cofactor']} == {p, q}
            assert gcd(record['residue'], p*q) == record['factor']
            methods[record['method']] += 1
            for k in ('pairs_visited', 'giant_steps', 'route_gcd_calls',
                      'global_only_pairs', 'skipped_giants'):
                costs[k] += record.get(k, 0)
        for p in primes:
            record = harvey_window(p, 8, 4, route=route)
            assert record['status'] in ('no_factor', 'order_too_small')
            prime_statuses[record['status']] += 1
        result[name] = dict(methods=methods, counts=costs, primes=prime_statuses)
    return result


def fingerprint_check():
    conditions = Counter()
    for p,q in combinations(primes_below(80), 2):
        n = p*q
        for base in (2, 3, 5):
            if gcd(base,n) != 1:
                continue
            for a in range(1,7):
                for b in range(1,7):
                    u = a*q+b*p
                    residual_exponent = a*n+b-u
                    lhs = pow(base, residual_exponent, n)
                    for modulus, expected in ((p,1), (q,pow(base,(n-1)*(a-b),q))):
                        assert lhs % modulus == expected
                    h = abs(a-b)
                    d = gcd(pow(base,(n-1)*h,n)-1,n)
                    if d == n:
                        assert lhs == 1
                        conditions['global_only'] += 1
                    elif d == 1:
                        assert gcd(lhs-1,n) == p
                        conditions['partial_only'] += 1
                    else:
                        assert d in (p,q)
                        conditions['fingerprint_split'] += 1
    return conditions


def compressed_check():
    count = 0
    for n in range(3,15):
        for babies in combinations(range(n),2):
            for giants in combinations([x for x in range(n) if x not in babies],2):
                expected = any(1 < gcd(n,g-b) < n for b in babies for g in giants)
                residues = list(compressed_cross_residues(n,babies,giants))
                assert len(residues) <= len(giants)
                assert expected == any(1 < gcd(n,x) < n for x in residues)
                count += 1
    return count


if __name__ == '__main__':
    example = harvey_window(319, 8, 4, route=True)
    print(json.dumps(dict(parameters=dict(r=8,m=4,base=2,prime_bound_exclusive=400),
                          full_windows=complete_census(), routing_identities=fingerprint_check(),
                          compressed_pairs_checked=compressed_check(), example=example), indent=2))
