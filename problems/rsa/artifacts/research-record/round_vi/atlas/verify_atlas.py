#!/usr/bin/env python3
"""Fixed known-family checks. No unknown-target or factor-recovery interface."""
from bisect import bisect_left, bisect_right
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
from random import Random
import json
import platform
import time

def subsets(components):
    values = [1]
    for c in components:
        values += [x*c for x in values]
    return values

def interval(p, q, m, t):
    d = t*t-4*p*q*m
    if t < 0 or d < 0:
        return None
    s = isqrt(d)
    lo, hi = -((-(t-s))//(2*q)), (t+s)//(2*q)
    return (lo, hi) if lo <= hi else None

class DSU:
    def __init__(self, n):
        self.parent, self.size, self.components = list(range(n)), [1]*n, n
    def root(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x
    def unite(self, a, b):
        a, b = self.root(a), self.root(b)
        if a == b:
            return
        if self.size[a] < self.size[b]:
            a, b = b, a
        self.parent[b] = a
        self.size[a] += self.size[b]
        self.components -= 1

def exact_rank(matrix, field=None):
    rows = [list(row) for row in matrix]
    if field:
        rows = [[x % field for x in row] for row in rows]
    h, w, k = len(rows), len(rows[0]), 0
    for j in range(w):
        pivot = next((i for i in range(k, h) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        for i in range(k+1, h):
            if not rows[i][j]:
                continue
            if field:
                multiple = rows[i][j]*pow(rows[k][j], -1, field) % field
                rows[i] = [(a-multiple*b) % field for a,b in zip(rows[i], rows[k])]
            else:
                a, b = rows[k][j], rows[i][j]
                g = gcd(abs(a), abs(b))
                rows[i] = [(a//g)*x-(b//g)*y for x,y in zip(rows[i], rows[k])]
                g = 0
                for x in rows[i]:
                    g = gcd(g, abs(x))
                if g > 1:
                    rows[i] = [x//g for x in rows[i]]
        k += 1
        if k == h:
            break
    return k

def graph_rank(matrix):
    n = len(matrix[0])
    graph = DSU(n+1)
    for row in matrix:
        support = [j for j,x in enumerate(row) if x]
        if support:
            lo, hi = support[0], support[-1]+1
            assert support == list(range(lo, hi))
            graph.unite(lo, hi)
    return n+1-graph.components

def mitm(components, cut, p, q, t):
    m = prod(components)
    xs, ys = sorted(subsets(components[:cut])), sorted(subsets(components[cut:]))
    graph, count, band = DSU(len(ys)+1), 0, interval(p,q,m,t)
    if band:
        for x in xs:
            lo = bisect_left(ys, (band[0]+x-1)//x)
            hi = bisect_right(ys, band[1]//x)
            if hi > lo:
                count += hi-lo
                graph.unite(lo,hi)
    return count, len(ys)+1-graph.components, xs, ys

def table(xs, ys, p, q, m, t):
    return [[int(q*x*y+p*(m//(x*y)) <= t) for y in ys] for x in xs]

def build_family(k, p=47, q=43):
    primes = [2,3,5,7,11,13,17,19,23,29,31,37]
    assert 1 <= k <= 6
    alpha, beta = primes[:2*k:2], primes[1:2*k:2]
    b = max(alpha+beta)
    separation = (p+1)*b**k
    us, vs, powers, prefix = [], [], [], 1
    for ab,bb in zip(alpha,beta):
        u,e = 1,0
        while u <= separation*prefix:
            u,e = u*ab,e+1
        v,f = 1,0
        while v < u:
            v,f = v*bb,f+1
        assert u > separation*prefix and u <= v < b*u
        us.append(u)
        vs.append(v)
        powers.append([ab,e,bb,f])
        prefix *= u
    vprod = prod(vs)
    return us,vs,prefix*vprod,q*prefix+p*vprod,powers

UM = (((1,0),(0,0)), ((0,1),(0,0)))
VM = (((0,0),(1,0)), ((1,0),(0,0)))

def multiply(row, matrix):
    return tuple(sum(row[i]*matrix[i][j] for i in range(2)) for j in range(2))

def automaton(mask,k):
    row = (1,0)
    for i in range(k):
        row = multiply(row, UM[(mask>>i)&1])
        row = multiply(row, VM[(mask>>(k+i))&1])
    return row[0]

def aggregate(k):
    row = (1,0)
    for _ in range(k):
        row = multiply(row, ((1,1),(0,0)))
        row = multiply(row, ((1,0),(1,0)))
    return row[0]

def main():
    start = time.perf_counter()
    counts = dict(arbitrary_interval_matrices=0,known_atlas_thresholds=0,
                  integer_endpoint_node_checks=0,known_atlas_cut_tables=0,
                  exact_rational_rank_equalities=0,finite_field_rank_equalities=0,
                  mitm_count_equalities=0,order_separation_families=0,
                  order_family_assignment_checks=0,width_two_assignment_checks=0,
                  interleaved_cut_rank_checks=0,grouped_cut_rank_checks=0,
                  automaton_sum_checks=0)
    def verify_rank(h, expected):
        assert expected == graph_rank(h) == exact_rank(h)
        counts['exact_rational_rank_equalities'] += 1
        for field in (2,101):
            assert expected == exact_rank(h,field)
            counts['finite_field_rank_equalities'] += 1
    rng = Random(20261201)
    for _ in range(160):
        n, rows = rng.randrange(1,17), rng.randrange(1,25)
        h = []
        for _ in range(rows):
            lo = rng.randrange(n+1)
            hi = rng.randrange(lo,n+1)
            h.append([int(lo <= j < hi) for j in range(n)])
        verify_rank(h, graph_rank(h))
        counts['arbitrary_interval_matrices'] += 1
    primes = (2,3,5,7,11,13,17)
    families = set()
    for r in range(1,8):
        for pattern in (0,1,2):
            exponents = [1 if pattern==0 else 2 if pattern==2 else 1+i%2 for i in range(r)]
            families.add(tuple(a**e for a,e in zip(primes[:r],exponents)))
    for cs in sorted(families,key=lambda x:(len(x),x)):
        m, products = prod(cs), subsets(cs)
        for p,q in ((47,43),(59,53)):
            ss = sorted(q*a+p*(m//a) for a in products)
            ts = {0,ss[0]-1,ss[0],ss[-1],ss[-1]+1,ss[len(ss)//4],ss[len(ss)//2],
                  ss[3*len(ss)//4],isqrt(4*p*q*m),isqrt(4*p*q*m)+1}
            for t in sorted(ts):
                band, direct_count = interval(p,q,m,t), 0
                for a in products:
                    expected = q*a+p*(m//a) <= t
                    assert expected == (band is not None and band[0] <= a <= band[1])
                    direct_count += expected
                    counts['integer_endpoint_node_checks'] += 1
                counts['known_atlas_thresholds'] += 1
                for cut in sorted({0,1,len(cs)//2,len(cs)-1}):
                    count,rank,xs,ys = mitm(cs,cut,p,q,t)
                    assert count == direct_count
                    counts['mitm_count_equalities'] += 1
                    h = table(xs,ys,p,q,m,t)
                    assert sum(map(sum,h)) == direct_count
                    verify_rank(h,rank)
                    counts['known_atlas_cut_tables'] += 1
    examples = []
    for k in range(1,7):
        p,q = 47,43
        us,vs,m,t,powers = build_family(k,p,q)
        cs = us+vs
        assert gcd(m,p*q)==1
        assert all(gcd(a,b)==1 for i,a in enumerate(cs) for b in cs[i+1:])
        observed = 0
        for mask,a in enumerate(subsets(cs)):
            actual = int(q*a+p*(m//a) <= t)
            expected = int(all(((mask>>i)&1)+((mask>>(k+i))&1)==1 for i in range(k)))
            assert actual == expected == automaton(mask,k)
            observed += actual
            counts['order_family_assignment_checks'] += 1
            counts['width_two_assignment_checks'] += 1
        assert observed == 2**k == aggregate(k)
        counts['automaton_sum_checks'] += 1
        count,rank,xs,ys = mitm(cs,k,p,q,t)
        assert count == 2**k and rank == 2**k
        h = table(xs,ys,p,q,m,t)
        assert all(sum(row)==1 for row in h)
        assert all(sum(row[j] for row in h)==1 for j in range(len(ys)))
        verify_rank(h,rank)
        counts['grouped_cut_rank_checks'] += 1
        interleaved = [x for pair in zip(us,vs) for x in pair]
        ranks = []
        for cut in range(2*k+1):
            count,rank,_,_ = mitm(interleaved,cut,p,q,t)
            assert count == 2**k and rank == (1 if cut%2==0 else 2)
            ranks.append(rank)
            counts['interleaved_cut_rank_checks'] += 1
        examples.append(dict(k=k,components=2*k,assignments=2**(2*k),accepted=observed,
                             multiplier_bits=m.bit_length(),grouped_middle_rank=2**k,
                             interleaved_max_rank=max(ranks),interleaved_cut_ranks=ranks,
                             prime_power_exponents=powers,
                             scalar_threshold_degree_lower_bound=2**(2*k)-1))
        counts['order_separation_families'] += 1
    result = dict(scope='Known supplied p,q and multiplier components; no unknown-target recovery.',
                  counts=counts,failures=0,examples=examples,python=platform.python_version(),
                  source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  runtime_seconds=round(time.perf_counter()-start,6),
                  limitation='Constructed input bit length grows exponentially in k; no superpolynomial bit-complexity lower bound.')
    Path(__file__).with_name('results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(counts=counts,failures=0,runtime_seconds=result['runtime_seconds'],
                         examples=[{key:row[key] for key in ('k','multiplier_bits',
                                    'grouped_middle_rank','interleaved_max_rank')} for row in examples]),indent=2))

if __name__ == '__main__':
    main()
