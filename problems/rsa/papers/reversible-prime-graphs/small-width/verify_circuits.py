#!/usr/bin/env python3
"""Solver-independent exact simulation of the finite witnesses. Dom the Developer."""
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parent

def prime(p):
    return p>=2 and all(p%d for d in range(2,int(p**0.5)+1))

def apply_gate(x,g,w):
    t=g['target']; c=g['controls']
    if not (0<=t<w and len(c)<=2 and len(c)==len(set(c))
            and all(0<=i<w and i!=t for i in c)):
        raise ValueError('Not a valid positive-control NCT gate')
    return x^(1<<t) if all(x&(1<<i) for i in c) else x

def apply_circuit(x,gates,w):
    for g in gates: x=apply_gate(x,g,w)
    return x

def verify(case):
    n=case['operand_width']; w=2*n; gates=case['gates']; count=1<<w
    perm=[apply_circuit(x,gates,w) for x in range(count)]
    assert len(set(perm))==count
    for x in range(count):
        assert apply_circuit(perm[x],gates[::-1],w)==x
        assert perm[apply_circuit(x,gates[::-1],w)]==x
    rows=[]
    for p in range(2,1<<n):
        if not prime(p): continue
        for q in range(2,p):
            if not prime(q): continue
            x=(p<<n)|q; states=[x]
            for g in gates:
                x=apply_gate(x,g,w); states.append(x)
            assert x==p*q
            assert apply_circuit(p*q,gates[::-1],w)==(p<<n)|q
            rows.append({'p':p,'q':q,'packed':(p<<n)|q,'product':p*q,'trace':states})
    return {'name':case['name'],'operand_width':n,'data_wires':w,
            'extra_data_wires':0,'nct_gate_count':len(gates),
            'not_gates':sum(len(g['controls'])==0 for g in gates),
            'cnot_gates':sum(len(g['controls'])==1 for g in gates),
            'toffoli_gates':sum(len(g['controls'])==2 for g in gates),
            'all_states_checked':count,'promised_pairs_checked':len(rows),
            'all_checks_passed':True,'traces':rows}

cases=json.loads((ROOT/'circuits.json').read_text())['circuits']
result={'public_byline':'Dom the Developer',
        'status':'independent exact simulation; does not itself prove minimality',
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'circuits_sha256':hashlib.sha256((ROOT/'circuits.json').read_bytes()).hexdigest(),
        'circuits':[verify(c) for c in cases]}
(ROOT/'circuit-verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({c['name']:{'gates':c['nct_gate_count'],'states':c['all_states_checked'],
                         'pairs':c['promised_pairs_checked'],'passed':True}
                  for c in result['circuits']},indent=2))
