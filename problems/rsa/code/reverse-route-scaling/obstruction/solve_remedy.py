#!/usr/bin/env python3
"""Bounded n=4 top-sentinel packing: test a single two-edge detour."""
import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path
import time
import z3

RSA=Path(__file__).resolve().parents[3]
HERE=RSA/"artifacts/reverse-route-scaling/obstruction"
def primes():
    return [p for p in range(2,16) if all(p%d for d in range(2,isqrt(p)+1))]

def solve(detour_p):
    ps=primes()
    rows=[dict(p=p,q=q,root=p*q,target=16*p+(14 if q==2 else q-1))
          for q in ps for p in ps if p>q]
    reserved={r[k] for r in rows for k in ['root','target']}
    assert len(reserved)==30
    s=z3.Solver(); s.set(timeout=60000,random_seed=0)
    all_layers=[]; byword={}
    for i,r in enumerate(rows):
        root,target=r['root'],r['target']
        length=(root^target).bit_count()+2*int((r['p'],r['q'])==(detour_p,2))
        layers=[]
        for t in range(length+1):
            layer={}
            for v in range(256):
                if v in reserved and v not in (root,target):continue
                if (v==root and t!=0) or (v==target and t!=length):continue
                a,b=(root^v).bit_count(),(target^v).bit_count()
                if a<=t and b<=length-t and (t-a)%2==0 and (length-t-b)%2==0:
                    var=z3.Bool(f'x_{i}_{t}_{v}')
                    layer[v]=var; byword.setdefault(v,[]).append(var)
            s.add(z3.PbEq([(v,1) for v in layer.values()],1) if layer else z3.BoolVal(False))
            layers.append(layer)
        for left,right in zip(layers,layers[1:]):
            for v,var in left.items():
                successors=[right[v^(1<<j)] for j in range(8) if v^(1<<j) in right]
                s.add(z3.Implies(var,z3.Or(successors)))
        all_layers.append(layers)
    for vs in byword.values():
        if len(vs)>1:s.add(z3.AtMost(*vs,1))
    tag=f'n4_top14_detour_{detour_p}_2'
    smt=s.to_smt2(); (HERE/(tag+'.smt2')).write_text(smt)
    start=time.monotonic(); status=s.check(); elapsed=time.monotonic()-start
    result=dict(operand_width=4,q2_sentinel=14,detouring_pair=[detour_p,2],
                status=str(status),seconds=elapsed,z3_version=z3.get_version_string(),
                smt_sha256=hashlib.sha256(smt.encode()).hexdigest())
    if status==z3.sat:
        model=s.model(); routes=[]; seen=set()
        for r,layers in zip(rows,all_layers):
            words=[]
            for layer in layers:
                chosen=[v for v,x in layer.items() if z3.is_true(model.eval(x))]
                assert len(chosen)==1; words.append(chosen[0])
            assert words[0]==r['root'] and words[-1]==r['target']
            assert len(words)==len(set(words)) and seen.isdisjoint(words)
            assert all((a^b).bit_count()==1 for a,b in zip(words,words[1:]))
            seen.update(words)
            routes.append({**r,'words':words})
        result['routes']=routes
        result['statistics']=dict(pair_count=15,
            hamming_sum=sum((r['root']^r['target']).bit_count() for r in rows),
            total_edges=sum(len(r['words'])-1 for r in routes),
            max_edges=max(len(r['words'])-1 for r in routes),occupied_words=len(seen))
    elif status==z3.unknown: result['reason_unknown']=s.reason_unknown()
    (HERE/(tag+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='routes'},indent=2),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--detour-p',type=int,choices=[11,13],required=True)
    solve(p.parse_args().detour_p)
