#!/usr/bin/env python3
"""Exact tiny-width vertex-disjoint shortest routing by Boolean DAG constraints.

Each pair has one chosen vertex per Hamming layer.  Chosen nonterminal
vertices require a chosen successor.  At most one pair can use a given word.
This finite encoding is equivalent to the requested disjoint-path problem.
It is research on widths 4 and 5 only; it is not a uniform factoring method.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import time
import z3

RSA = Path(__file__).resolve().parents[3]
HERE = RSA / "artifacts/reverse-route-followup/packing"

def primes(bound):
    return [p for p in range(2, bound)
            if all(p % d for d in range(2, p))]

def domain(n, encoding):
    b = 1 << n
    ps = primes(b)
    return [dict(p=p, q=q, root=p*q,
                 target=b*p + (q if encoding == 'raw' else (0 if q == 2 else q-1)))
            for q in ps for p in ps if p > q]

def shortest_dag(root, target):
    diff = root ^ target
    nodes = []
    sub = diff
    while True:
        nodes.append((root ^ sub, sub, sub.bit_count()))
        if not sub:
            break
        sub = (sub - 1) & diff
    return diff, sorted(nodes, key=lambda t: (t[2], t[0]))

def verify(result):
    n, encoding = result['operand_width'], result['encoding']
    expected = domain(n, encoding)
    assert len(expected) == len(result['routes'])
    seen = set()
    for want, route in zip(expected, result['routes']):
        assert all(route[k] == want[k] for k in want)
        words = route['words']
        assert words[0] == want['root'] and words[-1] == want['target']
        assert len(words) == (want['root'] ^ want['target']).bit_count() + 1
        assert all(0 <= w < 1 << (2*n) for w in words)
        assert all((a ^ b).bit_count() == 1 for a, b in zip(words, words[1:]))
        assert len(set(words)) == len(words)
        assert not seen.intersection(words)
        seen.update(words)
    return {'pair_count': len(expected),
            'total_edges': sum(len(r['words'])-1 for r in result['routes']),
            'max_edges': max(len(r['words'])-1 for r in result['routes']),
            'occupied_words': len(seen),
            'hamming_sum': sum((r['root'] ^ r['target']).bit_count() for r in expected)}

def solve(n, encoding, timeout):
    assert n in (4, 5), 'This experiment is explicitly bounded to 4 or 5 bits.'
    assert encoding in ('raw', 'separated')
    tag = f'{encoding}_{n}'
    pairs = domain(n, encoding)
    endpoints = [r[k] for r in pairs for k in ('root', 'target')]
    if len(set(endpoints)) != len(endpoints):
        raise ValueError('Endpoint collision makes disjoint paths impossible.')
    reserved = set(endpoints)
    solver = z3.Solver()
    solver.set(timeout=timeout*1000, random_seed=0)
    variables, byword, dags = [], {}, []
    for i, pair in enumerate(pairs):
        root, target = pair['root'], pair['target']
        diff, allnodes = shortest_dag(root, target)
        nodes = [(v, s, k) for v, s, k in allnodes
                 if v not in reserved or v in (root, target)]
        vs = {v: z3.Bool(f'x_{i}_{v}') for v, _, _ in nodes}
        for v, var in vs.items():
            byword.setdefault(v, []).append(var)
        solver.add(vs[root], vs[target])
        layers = [[vs[v] for v, _, k in nodes if k == level]
                  for level in range(diff.bit_count()+1)]
        for layer in layers:
            solver.add(z3.PbEq([(v, 1) for v in layer], 1) if layer else z3.BoolVal(False))
        successor_map = {}
        for v, sub, _ in nodes:
            remaining = diff ^ sub
            successors = []
            while remaining:
                bit = remaining & -remaining
                remaining ^= bit
                if (v ^ bit) in vs:
                    successors.append(v ^ bit)
            successor_map[v] = successors
            if v != target:
                solver.add(z3.Implies(vs[v], z3.Or([vs[w] for w in successors])))
        variables.append(vs)
        dags.append(successor_map)
    for group in byword.values():
        if len(group) > 1:
            solver.add(z3.AtMost(*group, 1))
    smt = solver.to_smt2()
    (HERE / f'{tag}.smt2').write_text(smt)
    start = time.monotonic()
    answer = solver.check()
    elapsed = time.monotonic()-start
    result = dict(operand_width=n, encoding=encoding, status=str(answer),
                  seconds=elapsed, z3_version=z3.get_version_string(),
                  vertex_variables=sum(map(len, variables)),
                  assertions=len(solver.assertions()),
                  model_sha256=hashlib.sha256(smt.encode()).hexdigest())
    if answer == z3.sat:
        model = solver.model()
        routes = []
        for pair, vs, successors in zip(pairs, variables, dags):
            path = [pair['root']]
            while path[-1] != pair['target']:
                choices = [v for v in successors[path[-1]] if z3.is_true(model.eval(vs[v]))]
                assert len(choices) == 1
                path.append(choices[0])
            route = {**pair, 'words': path,
                     'flip_order': [(a ^ b).bit_length()-1 for a,b in zip(path,path[1:])]}
            routes.append(route)
        result['routes'] = routes
        result['verified_statistics'] = verify(result)
    elif answer == z3.unknown:
        result['reason_unknown'] = solver.reason_unknown()
    (HERE / f'{tag}.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'routes'}), flush=True)
    return result

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--width', type=int, choices=[4, 5], required=True)
    parser.add_argument('--encoding', choices=['raw', 'separated'], required=True)
    parser.add_argument('--timeout', type=int, default=180)
    args = parser.parse_args()
    solve(args.width, args.encoding, args.timeout)
