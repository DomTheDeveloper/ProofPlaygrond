"""Small finite NCT circuit evaluation and independent exhaustive checks."""
import math


def prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n)+1))


def pairs(k):
    ps = [p for p in range(2, 1 << k) if prime(p)]
    return [(p,q) for p in ps for q in ps if p > q]


def compile_gates(gates):
    return [(1 << g['target'], sum(1 << c for c in g['controls'])) for g in gates]


def run_compiled(x, gates):
    for target, controls in gates:
        if x & controls == controls:
            x ^= target
    return x


def run_circuit(x, gates):
    return run_compiled(x, compile_gates(gates))


def verify_permutation(n, gates):
    for g in gates:
        assert 0 <= g['target'] < n
        assert len(g['controls']) <= 2
        assert len(set(g['controls'])) == len(g['controls'])
        assert all(0 <= c < n and c != g['target'] for c in g['controls'])
    compiled = compile_gates(gates)
    size = 1 << n
    forward = [run_compiled(x, compiled) for x in range(size)]
    backward = [run_compiled(x, compiled[::-1]) for x in range(size)]
    assert len(set(forward)) == size
    assert all(backward[forward[x]] == x for x in range(size))
    assert all(forward[backward[x]] == x for x in range(size))
    return forward, backward


def verify(k, gates):
    forward, backward = verify_permutation(2*k, gates)
    valid = []
    for p,q in pairs(k):
        x,y = (p << k)+q, p*q
        assert forward[x] == y
        assert backward[y] == x
        valid.append({'p':p, 'q':q, 'encoded':x, 'product':y})
    return {'passed': True, 'states': 1 << (2*k),
            'valid_pair_count':len(valid), 'valid_pairs':valid,
            'gate_count':len(gates),
            'type_counts':{name:sum(len(g['controls'])==count for g in gates)
                           for count,name in enumerate(('NOT','CNOT','Toffoli'))}}
