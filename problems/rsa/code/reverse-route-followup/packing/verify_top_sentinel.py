#!/usr/bin/env python3
"""Independent numerical checks for the final c=30 bounded construction."""
import json
from math import isqrt
from pathlib import Path

RSA=Path(__file__).resolve().parents[3]
HERE=RSA/"artifacts/reverse-route-followup/packing"
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def dist(a,b):
    return bin(a^b).count('1')

data=json.loads((HERE/'sentinel_30.json').read_text())
primes=[p for p in range(32) if prime(p)]
pairs={(p,q) for p in primes for q in primes if p>q}
assert len(pairs)==55 and data['status']=='sat'
assert {(r['p'],r['q']) for r in data['routes']}==pairs
assert len(data['routes'])==55
seen=set(); table={}; terminals=set(); total=0; maximum=0
for r in data['routes']:
    p,q=r['p'],r['q']; start=p*q; end=32*p+(30 if q==2 else q-1)
    ws=r['words']; assert r['root']==start and r['target']==end
    assert ws[0]==start and ws[-1]==end and all(0<=w<1024 for w in ws)
    assert len(ws)==len(set(ws)) and seen.isdisjoint(ws)
    seen.update(ws); terminals.add(end)
    for a,b in zip(ws,ws[1:]):
        mask=a^b; assert mask and mask&(mask-1)==0
        assert a not in table
        table[a]=b
    assert len(ws)-1==dist(start,end)
    total+=len(ws)-1; maximum=max(maximum,len(ws)-1)
assert terminals.isdisjoint(table)
assert (total,maximum,len(seen))==(316,9,371)
for p,q in pairs:
    z=p*q
    for _ in range(9):
        z=table.get(z,z)
    assert (z//32,2 if z%32==30 else z%32+1)==(p,q)
    assert table.get(z,z)==z

sums=[sum(dist(p*q,32*p+(c if q==2 else q-1)) for p,q in pairs) for c in range(32)]
assert all(value>=316 for c,value in enumerate(sums) if c!=14)
assert sums[14]==314 and sums[30]==316
roots={p*q:(p,q) for p,q in pairs}
targets14={32*p+(14 if q==2 else q-1):(p,q) for p,q in pairs}
obstructions=[]
for p,expected in [(17,{554,550,46}),(19,{614,558,110})]:
    q=2; start=p*q; end=32*p+14
    assert dist(start,end)==3
    predecessors={end^(1<<i) for i in range(10) if dist(start,end^(1<<i))==2}
    assert predecessors==expected
    owners=[]
    for w in sorted(predecessors):
        if w in roots:
            owner,role=roots[w],'root'
        else:
            owner,role=targets14[w],'terminal'
        assert owner!=(p,q)
        owners.append(dict(word=w,role=role,pair=list(owner)))
    assert all(dist(start,end^(1<<i))==4 for i in range(10)
               if end^(1<<i) not in predecessors)
    obstructions.append(dict(p=p,q=q,root=start,target=end,minimum_edges=5,owners=owners))

result=dict(operand_width=5,sentinel=30,pair_count=55,total_edges=316,max_edges=9,
            occupied_words=371,all_paths_shortest=True,
            hamming_sums_all_32_constants=sums,
            fourteen_obstructions=obstructions,
            aggregate_optimum_over_all_32_constants=316)
(HERE/'top_sentinel_verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='fourteen_obstructions'},indent=2))
