#!/usr/bin/env python3
"""Bounded, exhaustive shortest-route atlas for already known prime pairs.

One 2n-bit word per vertex, one toggled bit per edge. Distinct primes p>q
below 2**n, n=2..8. This enumerates endpoints; it is not an unknown-product
factor solver. Pair-specific graphs must not be mistaken for one decoder.
Python 3.10+; standard library only.
"""
from collections import Counter
from itertools import combinations, permutations
from math import factorial, isqrt
from pathlib import Path
import gzip
import hashlib
import json

ROOT = Path(__file__).resolve().parents[2] / "artifacts" / "reverse-route-atlas"
MAX_WIDTH = 8


def primes_below(bound):
    assert 0 < bound <= 1 << MAX_WIDTH
    return [p for p in range(2, bound)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def route_record(N, target):
    mask = N ^ target
    bits = [i for i in range(mask.bit_length()) if mask >> i & 1]
    h = len(bits)
    return dict(target=target, mask=mask, changed_bits=bits, distance=h,
                shortest_paths=factorial(h), dag_vertices=1 << h,
                dag_edges=h * (1 << (h - 1)) if h else 0)


def all_routes(N, bits):
    """Generate every shortest path once, given its endpoint difference bits."""
    target = N ^ sum(1 << i for i in bits)
    h = len(bits)
    for order in permutations(bits):
        words, z = [N], N
        for j, i in enumerate(order):
            z ^= 1 << i
            assert (z ^ target).bit_count() == h - j - 1
            words.append(z)
        assert z == target
        yield order, words


def explicit_dag(N, route):
    bits = route['changed_bits']
    nodes, edges = [N] * (1 << len(bits)), []
    for S in range(1 << len(bits)):
        if S:
            least = S & -S
            nodes[S] = nodes[S ^ least] ^ (1 << bits[least.bit_length() - 1])
        assert (nodes[S] ^ route['target']).bit_count() == len(bits) - S.bit_count()
        for j in range(len(bits)):
            if not S >> j & 1:
                edges.append([S, S | (1 << j)])
    assert len(set(nodes)) == route['dag_vertices']
    assert len(edges) == route['dag_edges'] and nodes[-1] == route['target']
    assert all((nodes[a] ^ nodes[b]).bit_count() == 1 for a, b in edges)
    return dict(nodes_by_subset=nodes, edges_by_subset=edges)


def path_at_rank(N, bits, rank):
    """Unrank a known-endpoint route; this does not recover an unknown mask."""
    remaining, order, words = list(bits), [], [N]
    assert remaining == sorted(set(remaining))
    assert 0 <= rank < factorial(len(remaining))
    while remaining:
        index, rank = divmod(rank, factorial(len(remaining) - 1))
        order.append(remaining.pop(index))
    for i in order:
        words.append(words[-1] ^ (1 << i))
    return order, words


def verify_patterns(p, q, n):
    N, b = p * q, 1 << n
    H, L = divmod(N, b)
    X, Y = H ^ p, L ^ q
    P = H + sum((1 - 2 * (H >> i & 1)) * (1 << i) * (X >> i & 1) for i in range(n))
    Q = L + sum((1 - 2 * (L >> i & 1)) * (1 << i) * (Y >> i & 1) for i in range(n))
    assert (P, Q, P * Q) == (p, q, N)
    assert ((N ^ (b * p + q)) >> n & 1) == 1 - (N >> n & 1)
    assert (N ^ (b * p + q)) & 1 == 0
    if N % 2:
        assert Y & 1 == 0 and X & 1 == 1 ^ (H & 1)
        if n >= 3:
            for i in (1, 2):
                assert (N >> i & 1) == ((p >> i & 1) ^ (q >> i & 1))
                assert (Y >> i & 1) == (p >> i & 1)
                assert ((X ^ Y) >> i & 1) == (H >> i & 1)
        if n >= 4:
            t = ((p >> 1 & 1) ^ (p >> 2 & 1)) & ((q >> 1 & 1) ^ (q >> 2 & 1))
            assert (N >> 3 & 1) == ((p >> 3 & 1) ^ (q >> 3 & 1) ^ t)
            gamma = 1 ^ (L >> 1 & 1) ^ (L >> 2 & 1)
            assert ((X ^ Y) >> 3 & 1) == ((H >> 3 & 1) ^ (gamma & ((Y >> 1 & 1) ^ (Y >> 2 & 1))))


def modular_checks():
    rows = []
    for k in range(1, 7):
        modulus, checked = 1 << k, 0
        for residue in range(1, modulus, 2):
            pairs = [(u, residue * pow(u, -1, modulus) % modulus)
                     for u in range(1, modulus, 2)]
            assert len(pairs) == 1 << (k - 1)
            for u, v in pairs:
                for target in (residue, residue + modulus):
                    parity = ((target - u * v) // modulus) & 1
                    lifts = [(a, c) for a in (0, 1) for c in (0, 1)
                             if ((u + a * modulus) * (v + c * modulus) - target) % (2 * modulus) == 0]
                    assert len(lifts) == 2 and all((a ^ c) == parity for a, c in lifts)
                t = (u - 1) // 2
                geometric = sum((-2 * t) ** j for j in range(k)) % modulus
                assert u * geometric % modulus == 1 and residue * geometric % modulus == v
                checked += 1
        rows.append(dict(k=k, odd_targets=modulus // 2, checked_pairs=checked,
                         pairs_per_target=1 << (k - 1), two_lifts_verified=True,
                         geometric_identity_verified=True))
    return rows


def worked_example():
    N, n, p, q = 143, 4, 13, 11
    raw = route_record(N, (p << n) | q)
    routes = [dict(flip_order=list(order), words=words)
              for order, words in all_routes(N, raw['changed_bits'])]
    solutions = []
    for a in (0, 1):
        for c in (0, 1):
            P, Q = 9 + 2 * a + 4 * c, 15 - 2 * a - 4 * c
            assert P * Q == 135 + 8 * (a ^ c)
            if P * Q == N and P > Q:
                solutions.append(dict(a=a, c=c, p=P, q=Q))
    assert solutions == [dict(a=0, c=1, p=13, q=11)]
    for rank, path in enumerate(routes):
        order, words = path_at_rank(N, raw['changed_bits'], rank)
        assert list(order) == path['flip_order'] and words == path['words']
    return dict(n=n, N=N, p=p, q=q, raw=raw, routes=routes,
                dag=explicit_dag(N, raw), algebraic_solutions=solutions)


def main():
    summaries = []
    pair_total = path_total = node_total = edge_total = 0
    with gzip.open(ROOT / 'route_catalog.jsonl.gz', 'wt', compresslevel=6) as catalog, \
         gzip.open(ROOT / 'all_paths_through_5_bits.txt.gz', 'wt', compresslevel=5) as paths, \
         gzip.open(ROOT / 'dags_through_6_bits.jsonl.gz', 'wt', compresslevel=6) as dags:
        paths.write('# >JSON starts a block. Path row: hex bit order|comma-separated word sequence.\n')
        paths.write('# Positions are numbered from zero. All word sequences start at N.\n')
        for n in range(2, MAX_WIDTH + 1):
            primes = primes_below(1 << n)
            stats = {name:dict(paths=0, dag_vertices=0, dag_edges=0, distance_histogram=Counter())
                     for name in ('raw', 'separated')}
            pair_count = 0
            for q, p in combinations(primes, 2):
                N, E = p * q, (p << n) | q
                A = (p << n) | (0 if q == 2 else q - 1)
                raw, sep = route_record(N, E), route_record(N, A)
                extra = 0 if N % 2 else 1
                assert A == E ^ (1 << extra) and raw['mask'] & (1 << extra) == 0
                assert sep['mask'] == raw['mask'] | (1 << extra)
                assert sep['distance'] == raw['distance'] + 1
                assert sep['shortest_paths'] == (raw['distance'] + 1) * raw['shortest_paths']
                verify_patterns(p, q, n)
                record = dict(n=n, data_bits=2 * n, N=N, p=p, q=q,
                              raw=raw, separated=sep, added_bit=extra)
                catalog.write(json.dumps(record, separators=(',', ':')) + '\n')
                pair_total += 1
                pair_count += 1
                for name, route in (('raw', raw), ('separated', sep)):
                    st = stats[name]
                    st['paths'] += route['shortest_paths']
                    st['dag_vertices'] += route['dag_vertices']
                    st['dag_edges'] += route['dag_edges']
                    st['distance_histogram'][route['distance']] += 1
                    if n <= 5:
                        paths.write('>' + json.dumps(dict(n=n, N=N, p=p, q=q, encoding=name, **route), separators=(',', ':')) + '\n')
                        written = 0
                        for order, words in all_routes(N, route['changed_bits']):
                            paths.write(''.join(format(i, 'x') for i in order) + '|' + ','.join(map(str, words)) + '\n')
                            written += 1
                        assert written == route['shortest_paths']
                        path_total += written
                    if n <= 6:
                        graph = explicit_dag(N, route)
                        dags.write(json.dumps(dict(n=n, N=N, p=p, q=q, encoding=name,
                                                   **route, **graph), separators=(',', ':')) + '\n')
                        node_total += len(graph['nodes_by_subset'])
                        edge_total += len(graph['edges_by_subset'])
            for st in stats.values():
                st['maximum_distance'] = max(st['distance_histogram'])
                st['distance_histogram'] = dict(sorted(st['distance_histogram'].items()))
            summaries.append(dict(n=n, primes=len(primes), pairs=pair_count, **stats))
            print(json.dumps(summaries[-1]), flush=True)
    assert pair_total == 2126 and path_total == 1632333
    assert node_total == 54738 and edge_total == 216807
    result = dict(domain='distinct primes p>q>=2 below 2^n, 2<=n<=8',
                  graph='one 2n-bit word per vertex; one bit flip per edge',
                  width_specific_pairs=pair_total, explicit_paths_through_width=5,
                  explicit_path_count=path_total, explicit_dags_through_width=6,
                  explicit_pair_specific_dag_nodes=node_total,
                  explicit_pair_specific_dag_edges=edge_total,
                  widths=summaries, modular_checks=modular_checks(),
                  caveats=['Pairs repeated at different slot widths are different graph instances.',
                           'DAG counts sum pair-specific intervals, not a merged graph.',
                           'Widths 7 and 8 use an exact mask-and-subset DAG representation.',
                           'Known prime pairs generate this catalog.',
                           'No all-width efficient mask selector or state-only router is established.'])
    (ROOT / 'summary.json').write_text(json.dumps(result, indent=2) + '\n')
    (ROOT / 'worked_143.json').write_text(json.dumps(worked_example(), indent=2) + '\n')
    hashes = {}
    for name in ('route_catalog.jsonl.gz', 'all_paths_through_5_bits.txt.gz',
                 'dags_through_6_bits.jsonl.gz', 'summary.json', 'worked_143.json'):
        file = ROOT / name
        hashes[name] = dict(bytes=file.stat().st_size, sha256=hashlib.sha256(file.read_bytes()).hexdigest())
    (ROOT / 'data_manifest.json').write_text(json.dumps(hashes, indent=2) + '\n')
    print(json.dumps(dict(pairs=pair_total, explicit_paths=path_total,
                          explicit_nodes=node_total, explicit_edges=edge_total)), flush=True)


if __name__ == '__main__':
    main()
