#!/usr/bin/env python3
"""Bounded exact-specification NCT synthesis for small prime-product maps.

Only small widths 2--4 are supported. Invalid inputs are unconstrained during
synthesis. Every emitted circuit is subsequently checked on the entire state
space, including both inverse identities. A satisfying result is an upper
bound, and a timeout is not an impossibility result.
"""
from __future__ import annotations
import argparse
import itertools
import json
import math
import time
from pathlib import Path

import z3


def prime(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def pairs(k: int):
    ps = [p for p in range(2, 1 << k) if prime(p)]
    return [(p, q) for p in ps for q in ps if p > q]


def gate_apply(x: int, gate: dict) -> int:
    mask = sum(1 << bit for bit in gate['controls'])
    return x ^ ((1 << gate['target']) if x & mask == mask else 0)


def run_circuit(x: int, gates: list[dict]) -> int:
    for gate in gates:
        x = gate_apply(x, gate)
    return x


def verify(k: int, gates: list[dict]) -> dict:
    n = 2*k
    for g in gates:
        assert 0 <= g['target'] < n
        assert len(g['controls']) <= 2
        assert len(set(g['controls'])) == len(g['controls'])
        assert all(0 <= c < n and c != g['target'] for c in g['controls'])
    size = 1 << n
    forward = [run_circuit(x, gates) for x in range(size)]
    backward = [run_circuit(x, gates[::-1]) for x in range(size)]
    assert len(set(forward)) == size
    assert all(backward[forward[x]] == x for x in range(size))
    assert all(forward[backward[x]] == x for x in range(size))
    valid = []
    for p, q in pairs(k):
        x, y = (p << k) + q, p*q
        assert forward[x] == y
        assert backward[y] == x
        valid.append({'p': p, 'q': q, 'encoded': x, 'product': y})
    return {'passed': True, 'states': size, 'valid_pair_count': len(valid),
            'valid_pairs': valid, 'gate_count': len(gates),
            'type_counts': {name: sum(len(g['controls']) == count for g in gates)
                            for count, name in enumerate(('NOT','CNOT','Toffoli'))}}


def synthesize(k: int, length: int, timeout_ms: int, seed: int = 0) -> dict:
    assert 2 <= k <= 4
    n = 2*k
    started = time.perf_counter()
    solver = z3.Solver()
    solver.set(timeout=timeout_ms, random_seed=seed)
    targets = [z3.BitVec(f't_{j}', n) for j in range(length)]
    controls = [z3.BitVec(f'c_{j}', n) for j in range(length)]
    one = z3.BitVecVal(1, n)
    zero = z3.BitVecVal(0, n)
    for j in range(length):
        t, c = targets[j], controls[j]
        solver.add(t != 0, t & (t-one) == 0, t & c == 0)
        solver.add(z3.PbLe([(z3.Extract(i,i,c) == 1, 1) for i in range(n)], 2))
        if j:
            solver.add(z3.Or(t != targets[j-1], c != controls[j-1]))
    for row, (p,q) in enumerate(pairs(k)):
        x = z3.BitVecVal((p << k) + q, n)
        for j, (t,c) in enumerate(zip(targets,controls)):
            y = z3.BitVec(f's_{row}_{j}', n)
            solver.add(y == x ^ z3.If(x & c == c, t, zero))
            x = y
        solver.add(x == p*q)
    constructed = time.perf_counter()
    check = solver.check()
    checked = time.perf_counter()
    record = {'k': k, 'wires': n, 'length': length,
              'timeout_ms': timeout_ms, 'seed': seed, 'status': str(check),
              'build_seconds': constructed-started,
              'solve_seconds': checked-constructed,
              'z3_version': z3.get_version_string()}
    if check == z3.sat:
        model = solver.model()
        gates = []
        for t,c in zip(targets,controls):
            tv, cv = model.eval(t).as_long(), model.eval(c).as_long()
            gates.append({'target': tv.bit_length()-1,
                          'controls': [i for i in range(n) if (cv >> i)&1]})
        record['gates'] = gates
        record['verification'] = verify(k, gates)
    elif check == z3.unknown:
        record['reason_unknown'] = solver.reason_unknown()
    record['total_seconds'] = time.perf_counter()-started
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--k', type=int, choices=(2,3,4), required=True)
    parser.add_argument('--length', type=int, required=True)
    parser.add_argument('--timeout-ms', type=int, default=30000)
    parser.add_argument('--seed', type=int, default=0)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = synthesize(args.k, args.length, args.timeout_ms, args.seed)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({key: value for key,value in result.items()
                      if key not in ('gates','verification')}, indent=2))
    if result.get('verification'):
        print(json.dumps(result['verification'], indent=2))


if __name__ == '__main__':
    main()
