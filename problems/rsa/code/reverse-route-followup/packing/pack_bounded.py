#!/usr/bin/env python3
"""Exact bounded detour packing for the separated five-bit toy domain.

All pairs use shortest paths except (19,2), which is allowed two additional
edges.  A time-expanded Boolean model chooses one word at every time and
excludes reuse of any word, both within and between routes.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import time
import z3
from pack_shortest import domain

RSA = Path(__file__).resolve().parents[3]
HERE = RSA / "artifacts/reverse-route-followup/packing"

def main():
    n = 5
    width = 2*n
    pairs = domain(n, 'separated')
    reserved = {r[k] for r in pairs for k in ('root','target')}
    solver = z3.Solver()
    solver.set(timeout=180000, random_seed=0)
    byword, all_variables = {}, []
    for i, pair in enumerate(pairs):
        root, target = pair['root'], pair['target']
        d = (root ^ target).bit_count()
        length = d + (2 if (pair['p'], pair['q']) == (19,2) else 0)
        layers = []
        for t in range(length+1):
            vertices = []
            for v in range(1<<width):
                if v in reserved and v not in (root, target):
                    continue
                if (v == root and t != 0) or (v == target and t != length):
                    continue
                a,b = (root ^ v).bit_count(), (target ^ v).bit_count()
                if a <= t and b <= length-t and (t-a)%2 == 0 and (length-t-b)%2 == 0:
                    vertices.append(v)
            layer = {v:z3.Bool(f'x_{i}_{t}_{v}') for v in vertices}
            solver.add(z3.PbEq([(x,1) for x in layer.values()],1) if layer else z3.BoolVal(False))
            for v,x in layer.items():
                byword.setdefault(v,[]).append(x)
            layers.append(layer)
        for left,right in zip(layers,layers[1:]):
            for v,x in left.items():
                solver.add(z3.Implies(x,z3.Or([right[v^(1<<k)] for k in range(width)
                                              if (v^(1<<k)) in right])))
        all_variables.append(layers)
    for group in byword.values():
        if len(group)>1:
            solver.add(z3.AtMost(*group,1))
    smt = solver.to_smt2()
    (HERE/'separated_5_detour2.smt2').write_text(smt)
    start = time.monotonic()
    status = solver.check()
    result = dict(operand_width=5,encoding='separated',status=str(status),
                  seconds=time.monotonic()-start,z3_version=z3.get_version_string(),
                  vertex_variables=sum(len(layer) for layers in all_variables for layer in layers),
                  assertions=len(solver.assertions()),
                  model_sha256=hashlib.sha256(smt.encode()).hexdigest())
    if status == z3.sat:
        model = solver.model()
        routes,occupied = [],set()
        for pair,layers in zip(pairs,all_variables):
            path=[]
            for layer in layers:
                choices=[v for v,x in layer.items() if z3.is_true(model.eval(x))]
                assert len(choices)==1
                path.append(choices[0])
            assert path[0]==pair['root'] and path[-1]==pair['target']
            assert all((a^b).bit_count()==1 for a,b in zip(path,path[1:]))
            assert len(set(path))==len(path)
            assert not occupied.intersection(path)
            occupied.update(path)
            routes.append({**pair,'words':path,
                           'flip_order':[(a^b).bit_length()-1 for a,b in zip(path,path[1:])]})
        result['routes']=routes
        result['verified_statistics']=dict(pair_count=len(routes),
            total_edges=sum(len(r['words'])-1 for r in routes),
            max_edges=max(len(r['words'])-1 for r in routes),
            occupied_words=len(occupied),
            hamming_sum=sum((r['root']^r['target']).bit_count() for r in routes))
    elif status == z3.unknown:
        result['reason_unknown']=solver.reason_unknown()
    (HERE/'separated_5_detour2.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='routes'}),flush=True)

if __name__=='__main__':
    main()
