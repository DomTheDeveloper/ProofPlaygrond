#!/usr/bin/env python3
"""Bounded exact positive-NCT synthesis on the distinct ordered prime promise.

Byline: Dom the Developer
The current word has exactly 2*n data bits; the circuit schedule is external.
Only prime pairs 2 <= q < p < 2**n are specified. Other input rows are don't-cares.
State columns pack the promised rows into bitvectors, unlike row-based encodings.
A SAT witness is independently replayed on every state at these toy widths.
UNSAT proves exclusion only for the given finite depth and model. UNKNOWN is not
a lower-bound result. Adjacent equal involutions are removed safely for minimum
length search. No claim of all-width polynomial construction is made.
"""
import argparse
import itertools
import json
import platform
import time
from pathlib import Path

import z3


def prime(p):
    return p >= 2 and all(p % k for k in range(2, int(p ** 0.5) + 1))


def specification(n):
    ps = [p for p in range(2, 1 << n) if prime(p)]
    pairs = [(p, q) for p in ps for q in ps if p > q]
    return pairs, [(p << n) | q for p, q in pairs], [p * q for p, q in pairs]


def apply(word, gates):
    for target, controls in gates:
        if all((word >> control) & 1 for control in controls):
            word ^= 1 << target
    return word


def solve(n, depth, timeout_ms):
    pairs, xs, ys = specification(n)
    w, r = 2 * n, len(xs)
    allones = z3.BitVecVal((1 << r) - 1, r)
    start = [sum(((x >> i) & 1) << j for j, x in enumerate(xs)) for i in range(w)]
    end = [sum(((y >> i) & 1) << j for j, y in enumerate(ys)) for i in range(w)]
    s = z3.SolverFor('QF_BV')
    s.set(timeout=timeout_ms)
    state = [[z3.BitVec(f's_{k}_{i}', r) for i in range(w)] for k in range(depth + 1)]
    gates = []
    for i in range(w):
        s.add(state[0][i] == start[i], state[-1][i] == end[i])

    def select(cols, which):
        ans = allones
        for i in reversed(range(w)):
            ans = z3.If(which == i, cols[i], ans)
        return ans

    for k in range(depth):
        t, a, b = [z3.BitVec(f'{name}_{k}', w.bit_length()) for name in ('t', 'a', 'b')]
        # Sentinel w means an absent control (the all-one column).
        s.add(z3.ULT(t, w), z3.ULE(a, w), z3.ULE(b, w), z3.ULE(a, b),
              z3.Or(a != b, a == w), a != t, b != t)
        gates.append((t, a, b))
        cond = select(state[k], a) & select(state[k], b)
        for i in range(w):
            s.add(state[k + 1][i] == (state[k][i] ^
                  z3.If(t == i, cond, z3.BitVecVal(0, r))))
        if k:
            tp, ap, bp = gates[-2]
            s.add(z3.Or(t != tp, a != ap, b != bp))
    before = time.perf_counter()
    result = s.check()
    elapsed = time.perf_counter() - before
    record = {'operand_slot_width': n, 'depth': depth, 'status': str(result),
              'solve_seconds': elapsed, 'timeout_ms': timeout_ms}
    if result == z3.unknown:
        record['reason_unknown'] = s.reason_unknown()
    if result == z3.sat:
        model = s.model()
        chosen = []
        for t, a, b in gates:
            ti, ai, bi = [model.eval(g).as_long() for g in (t, a, b)]
            chosen.append((ti, [c for c in (ai, bi) if c != w]))
        assert [apply(x, chosen) for x in xs] == ys
        image = [apply(x, chosen) for x in range(1 << w)]
        assert len(set(image)) == 1 << w
        assert all(apply(y, chosen[::-1]) == x for x, y in enumerate(image))
        record.update(gates=chosen, promised_rows_verified=len(xs),
                      full_state_permutation_inverse_verified=1 << w)
    return record


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--n', type=int, default=3, choices=range(2, 5))
    parser.add_argument('--depths', default='5,6,7,8')
    parser.add_argument('--timeout-ms', type=int, default=15000)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--continue-after-sat', action='store_true')
    args = parser.parse_args()
    pairs, xs, ys = specification(args.n)
    w = 2 * args.n
    lower = sum(any(((x ^ y) >> i) & 1 for x, y in zip(xs, ys)) for i in range(w))
    report = {'byline': 'Dom the Developer', 'z3_version': z3.get_version_string(),
              'python_version': platform.python_version(),
              'model': {'operand_slot_width': args.n, 'data_bits': w, 'ancilla_bits': 0,
                        'bit_0': 'least significant', 'gate_library': 'positive NOT/CNOT/Toffoli',
                        'gate_cost': 'one per gate, sequential gate count',
                        'number_of_available_gates': w * (1 + w - 1 + (w - 1) * (w - 2) // 2),
                        'control': 'fixed external circuit schedule'},
              'domain': 'all prime pairs 2 <= q < p < 2**n, leading zero padding allowed',
              'pairs': pairs, 'packed_inputs': xs, 'products': ys,
              'changed_target_lower_bound': lower, 'runs': []}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    for depth in map(int, args.depths.split(',')):
        record = solve(args.n, depth, args.timeout_ms)
        report['runs'].append(record)
        args.output.write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps(record), flush=True)
        if record['status'] == 'sat' and not args.continue_after_sat:
            break


if __name__ == '__main__':
    main()
