#!/usr/bin/env python3
"""Reproduce fixed-factor linear NCT circuits and bounded exhaustive checks.

These are fixed-q circuit families. They do not solve the all-prime-pairs
conjecture, since the constant factor is part of the circuit specification.
All bit indices are zero-based, with bit0 least significant.
"""
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
from time import perf_counter
import json

from nct_common import compile_gates, run_compiled, verify_permutation


def gate(target, *controls):
    return {'target':target, 'controls':list(controls)}


def swap(a,b):
    return [gate(b,a), gate(a,b), gate(b,a)]


def q2_all_p(k):
    """3k+1 gates, all p<2^k."""
    assert k >= 2
    gates = [gate(1)]
    for i in range(1,k-1):
        gates.extend(swap(k+i,1+i))
    gates.extend(swap(k,1))
    gates.extend(swap(2*k-1,k))
    assert len(gates) == 3*k+1
    return gates


def q2_odd_p(k):
    """2k-1 gates, all odd p<2^k."""
    assert k >= 2
    gates = [gate(k)]
    for j in range(1,k):
        gates.extend([gate(j+1,k+j),gate(k+j,j+1)])
    assert len(gates) == 2*k-1
    return gates


Q3_LOCAL = [gate(0,2),gate(1,0,2),gate(2,0,1),gate(0,1),
            gate(1,2),gate(0,1,2),gate(1,0)]
Q3_MAP = (0,3,1,4,2,5,6,7)


def q3_family(k, odd_only=False):
    """9k+2 gates for allp, or9k-8 for oddp, on exactly2k wires."""
    assert k >= 2
    if odd_only:
        # The first streaming step has x0=1,c0=0 -> y0=1,c1=1.
        # Low bit0 and old high p0 already store these two output bits.
        gates = [gate(1)]
        first = 1
    else:
        # Clear the low constant3, then move p into the now-zero low field.
        gates = [gate(0),gate(1)]
        first = 0
    for i in range(first,k):
        gates.extend([gate(i,k+i),gate(k+i,i)])
    for i in range(first,k):
        wires = [i,k,k+1]
        for g in Q3_LOCAL:
            gates.append(gate(wires[g['target']],
                              *(wires[c] for c in g['controls'])))
    assert len(gates) == 9*k+(-8 if odd_only else 2)
    return gates


def shortest_q3_local():
    """Complete unweighted BFS, serving as a reproducible finite search."""
    choices = [gate(t,*cs) for nc in range(3) for t in range(3)
               for cs in combinations([i for i in range(3) if i!=t],nc)]
    compiled = [compile_gates([g]) for g in choices]
    start = tuple(range(8))
    queue = deque([start]); previous={start:None}; steps={}; depths={start:0}
    explored=Counter(); begun=perf_counter()
    while queue:
        state=queue.popleft(); explored[depths[state]]+=1
        if state == Q3_MAP:
            break
        for j,c in enumerate(compiled):
            nxt=tuple(run_compiled(x,c) for x in state)
            if nxt not in previous:
                previous[nxt]=state; steps[nxt]=j
                depths[nxt]=depths[state]+1;queue.append(nxt)
    assert Q3_MAP in previous
    state=Q3_MAP; circuit=[]
    while state!=start:
        circuit.append(choices[steps[state]]);state=previous[state]
    circuit.reverse()
    assert len(circuit)==7
    assert tuple(run_compiled(x,compile_gates(circuit)) for x in range(8))==Q3_MAP
    return {'wires':3,'permutation':Q3_MAP,'gates':circuit,'gate_count':len(circuit),
            'method':'Breadth-first search through three-bit permutations; unit NCT cost.',
            'bfs_discovered_states':len(previous),'bfs_expanded_by_depth':dict(explored),
            'elapsed_seconds':perf_counter()-begun}


def check_family(name, k, q, gates, odd_only):
    begun=perf_counter()
    forward, backward=verify_permutation(2*k,gates)
    domain=range(1 if odd_only else 0,1<<k,2 if odd_only else 1)
    for p in domain:
        x=(p<<k)+q
        assert forward[x]==p*q
        assert backward[p*q]==x
    return {'name':name,'k':k,'wires':2*k,'q':q,'odd_p_only':odd_only,
            'gate_count':len(gates),'all_p_domain_count':len(domain),
            'all_register_states_checked':1<<(2*k),
            'verification_seconds':perf_counter()-begun,'passed':True}


def main():
    root=Path(__file__).resolve().parents[2]/'artifacts'/'reversible-prime-multiplication'
    local=shortest_q3_local()
    (root/'fixed-q3-local-circuit.json').write_text(json.dumps(local,indent=2)+'\n')
    assert tuple(run_compiled(x,compile_gates(Q3_LOCAL)) for x in range(8))==Q3_MAP
    results=[]
    for k in range(2,9):
        for name,q,fn,odd in (
            ('q2_all_p',2,q2_all_p,False),('q2_odd_p',2,q2_odd_p,True),
            ('q3_all_p',3,q3_family,False),
            ('q3_odd_p',3,lambda width:q3_family(width,True),True)):
            r=check_family(name,k,q,fn(k),odd)
            results.append(r)
    output={'status':'all checks passed','scope':'Fixed q=2 or q=3 circuit families only.',
            'local_q3_gate_count':len(Q3_LOCAL),'results':results}
    (root/'fixed-factor-checks.json').write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps(output,indent=2))


if __name__=='__main__':
    main()
