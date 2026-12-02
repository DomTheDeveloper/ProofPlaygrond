#!/usr/bin/env python3
"""Toy constructive NCT upper bound. By Dom the Developer."""
import heapq
import itertools
import json
import random
import resource
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parent
W=8
ALL=(1<<W)-1
PRIMES=[2,3,5,7,11,13]
ROWS=[(p,q,(p<<4)|q,p*q) for i,p in enumerate(PRIMES) for q in PRIMES[:i]]
COST=[1,1,1,4,10,16,28]

def positive_mct(controls,target):
    controls=tuple(controls)
    if len(controls)<=2:return [(target,controls)]
    borrowed=next(i for i in range(W) if i!=target and i not in controls)
    left=controls[:(len(controls)+1)//2]
    right=controls[(len(controls)+1)//2:]
    a=positive_mct(left,borrowed)
    b=positive_mct(right+(borrowed,),target)
    return a+b+a+b

def macro(u,target,mask):
    controls=tuple(i for i in range(W) if mask&(1<<i))
    negative=tuple(i for i in controls if not u&(1<<i))
    ns=[(i,()) for i in negative]
    return ns+positive_mct(controls,target)+ns[::-1]

def apply(x,g):
    t,cs=g
    if all(x&(1<<c) for c in cs):x^=1<<t
    return x

def commute(a,b):return a[0] not in b[1] and b[0] not in a[1]

def append_simplified(gates,g):
    for i in range(len(gates)-1,-1,-1):
        if gates[i]==g:
            del gates[i]
            return
        if not commute(gates[i],g):break
    gates.append(g)

def masks_by_cost(u,t):
    other=[i for i in range(W) if i!=t]
    result=[]
    for k in range(7):
        for c in itertools.combinations(other,k):
            mask=sum(1<<i for i in c)
            cost=COST[k]+2*((~u)&mask&ALL).bit_count()
            result.append((cost,mask))
    return sorted(result)

SETUP_START=time.perf_counter()
OPTIONS={(u,t):masks_by_cost(u,t) for u in range(1<<W) for t in range(W)}

def edge(u,t,fixed):
    diffs=[(u^f)&(ALL^(1<<t)) for f in fixed]
    if 0 in diffs:return None
    for cost,mask in OPTIONS[u,t]:
        if all(mask&d for d in diffs):return cost,mask
    return None

def path(start,goal,fixed):
    if start==goal:return []
    distance={start:0}; previous={}; heap=[(0,start)]
    while heap:
        distance_u,u=heapq.heappop(heap)
        if distance[u]!=distance_u:continue
        if u==goal:
            result=[]
            while u!=start:
                old,t,mask=previous[u]
                result.append((old,t,mask));u=old
            return result[::-1]
        for t in range(W):
            e=edge(u,t,fixed)
            if e is None:continue
            cost,mask=e;v=u^(1<<t)
            if distance_u+cost<distance.get(v,10**9):
                distance[v]=distance_u+cost
                previous[v]=(u,t,mask)
                heapq.heappush(heap,(distance[v],v))
    return None

def validate_macro(u,t,mask,gates):
    assert mask.bit_count()<=6 and not mask&(1<<t)
    for x in range(1<<W):
        y=x
        for g in gates:y=apply(y,g)
        expected=x^(1<<t) if x&mask==u&mask else x
        assert y==expected

MACRO_CHECKED=set()
def construct(order):
    states=[r[2] for r in ROWS];fixed=set();gates=[];macro_count=0
    for row in order:
        goal=ROWS[row][3]
        route=path(states[row],goal,fixed)
        if route is None:return None
        for old,t,mask in route:
            block=macro(old,t,mask)
            key=(old&mask,t,mask)
            if key not in MACRO_CHECKED:
                validate_macro(old,t,mask,block)
                MACRO_CHECKED.add(key)
            for g in block:
                states=[apply(x,g) for x in states]
                append_simplified(gates,g)
            macro_count+=1
        assert states[row]==goal
        fixed.add(goal)
    assert states==[r[3] for r in ROWS]
    return gates,macro_count

def validate(gates):
    perm=[]
    for x in range(1<<W):
        y=x
        for g in gates:y=apply(y,g)
        z=y
        for g in gates[::-1]:z=apply(z,g)
        assert z==x
        perm.append(y)
    assert len(set(perm))==1<<W
    for p,q,x,y in ROWS:assert perm[x]==y

def verify_macro_decomposition():
    for k in range(7):
        controls=tuple(range(k));t=7
        gates=positive_mct(controls,t)
        assert len(gates)==COST[k]
        for x in range(1<<W):
            y=x
            for g in gates:y=apply(y,g)
            expected=x^(1<<t) if all(x&(1<<c) for c in controls) else x
            assert y==expected

verify_macro_decomposition()
setup_seconds=time.perf_counter()-SETUP_START
start=time.perf_counter();rng=random.Random(20261202);best=None;trials=[]
for trial in range(100):
    order=list(range(len(ROWS)))
    if trial:rng.shuffle(order)
    result=construct(order)
    elapsed=time.perf_counter()-start
    trials.append({'trial':trial,'elapsed_seconds':elapsed,'gate_count':None if result is None else len(result[0])})
    if result is not None and (best is None or len(result[0])<len(best[0])):
        best=result
        verify_start=time.perf_counter();validate(best[0]);verify_seconds=time.perf_counter()-verify_start
        receipt={'public_byline':'Dom the Developer','operand_width':4,'data_wires':8,'extra_data_wires':0,'promised_pairs':15,
                 'model':'positive-control NCT, unit gate count','status':'verified constructive upper bound, not a minimum claim',
                 'gate_count':len(best[0]),'macro_count':best[1],
                 'setup_seconds':setup_seconds,'search_seconds_to_witness':elapsed,
                 'verification_seconds_for_witness':verify_seconds,
                 'total_setup_search_verify_seconds_to_witness':setup_seconds+elapsed+verify_seconds,
                 'process_peak_rss_kib_linux':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'trial':trial,
                 'gate_schedule':[{'target':t,'controls':list(c)} for t,c in best[0]],
                 'all_states_verified':256,'all_promised_pairs_verified':15,
                 'each_used_macro_checked_on_all_256_states':True}
        (ROOT/'n4/constructive-upper.json').write_text(json.dumps(receipt,indent=2)+'\n')
        print(f'New upper bound {len(best[0])} NCT gates at {elapsed:.3f}s',flush=True)
    if elapsed>35:break
(ROOT/'n4/constructive-trials.json').write_text(json.dumps(trials,indent=2)+'\n')
assert best is not None
