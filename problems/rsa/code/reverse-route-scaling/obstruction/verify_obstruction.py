#!/usr/bin/env python3
"""Independent finite verification; does not import the solver script or Z3."""
import hashlib
import json
from math import isqrt
from pathlib import Path

RSA=Path(__file__).resolve().parents[3]
HERE=RSA/"artifacts/reverse-route-scaling/obstruction"
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def dist(a,b):
    return bin(a^b).count('1')
ps=[p for p in range(16) if prime(p)]
pairs={(p,q) for p in ps for q in ps if p>q}
target=lambda p,q:16*p+(14 if q==2 else q-1)
roots={p*q:(p,q) for p,q in pairs}
terminals={target(p,q):(p,q) for p,q in pairs}
reserved=roots.keys()|terminals.keys()
assert len(pairs)==15 and len(reserved)==30
assert sum(dist(p*q,target(p,q)) for p,q in pairs)==62
obstructions=[]
for p in [11,13]:
    start,stop=p*2,target(p,2)
    assert dist(start,stop)==3
    preds=[stop^(1<<j) for j in range(8) if dist(start,stop^(1<<j))==2]
    unreserved=[v for v in preds if v not in reserved]
    assert unreserved==[158]
    owners=[dict(word=v,pair=list(terminals[v])) for v in sorted(preds) if v!=158]
    assert all(terminals[v]!=(p,2) for v in preds if v!=158)
    assert all(dist(start,stop^(1<<j))==4 for j in range(8) if stop^(1<<j) not in preds)
    obstructions.append(dict(pair=[p,2],root=start,terminal=stop,
                             shortest_predecessors=sorted(preds),
                             occupied_terminal_owners=owners,forced_shared_word=158))

data=json.loads((HERE/'n4_top14_detour_11_2.json').read_text())
assert data['status']=='sat' and {(r['p'],r['q']) for r in data['routes']}==pairs
assert len(data['routes'])==15
seen=set(); transition={}; total=0; maximum=0
for r in data['routes']:
    p,q=r['p'],r['q']; ws=r['words']; start,stop=p*q,target(p,q)
    assert r['root']==start and r['target']==stop and ws[0]==start and ws[-1]==stop
    assert all(0<=v<256 for v in ws)
    assert len(ws)==len(set(ws)) and seen.isdisjoint(ws)
    seen.update(ws)
    for a,b in zip(ws,ws[1:]):
        change=a^b
        assert change>0 and change&(change-1)==0 and a not in transition
        transition[a]=b
    assert len(ws)-1==dist(start,stop)+(2 if (p,q)==(11,2) else 0)
    total+=len(ws)-1; maximum=max(maximum,len(ws)-1)
assert terminals.keys().isdisjoint(transition)
assert (total,maximum,len(seen))==(64,7,79)
for p,q in pairs:
    z=p*q
    for _ in range(7):z=transition.get(z,z)
    assert (z//16,2 if z%16==14 else z%16+1)==(p,q)
    assert transition.get(z,z)==z

result=dict(width=4,sentinel=14,pair_count=15,hamming_sum=62,
            shared_word_obstruction=obstructions,minimum_extra_edges=2,
            attained_total_edges=64,max_edges=7,occupied_words=79,
            detouring_pair=[11,2],
            detouring_path=next(r['words'] for r in data['routes'] if (r['p'],r['q'])==(11,2)),
            witness_sha256=hashlib.sha256((HERE/'n4_top14_detour_11_2.json').read_bytes()).hexdigest())
(HERE/'independent_verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
