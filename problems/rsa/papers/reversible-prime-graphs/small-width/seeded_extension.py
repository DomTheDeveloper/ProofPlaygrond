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


# Separate seeded-extension experiment. The unseeded witness is never rewritten.
EXPERIMENT_START=SETUP_START
CANONICAL_N3=[(3,(1,5)),(2,(1,4)),(5,()),(1,(0,4)),
              (5,(3,4)),(3,(1,)),(4,(1,2)),(2,(0,1))]
SWAPS=[(3,4),(4,5),(5,6)]
SEED=[]
for a,b in SWAPS:
    SEED.extend([(a,(b,)),(b,(a,)),(a,(b,))])
SEED.extend(CANONICAL_N3)
assert len(SEED)==17
OLD=[i for i,(p,q,_,_) in enumerate(ROWS) if p<8 and q<8]
NEW=[i for i in range(len(ROWS)) if i not in OLD]
assert len(OLD)==6 and len(NEW)==9
INITIAL=[]
for _,_,x,_ in ROWS:
    for g in SEED:x=apply(x,g)
    INITIAL.append(x)
for i in OLD:assert INITIAL[i]==ROWS[i][3]
verify_macro_decomposition()
setup_seconds=time.perf_counter()-EXPERIMENT_START

def apply_list(x,gates):
    for g in gates:x=apply(x,g)
    return x

def construct_seeded(order):
    states=INITIAL.copy()
    fixed={ROWS[i][3] for i in OLD}
    correction=[]
    macro_count=0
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
            # The whole macro must leave every already fixed output unchanged.
            for f in fixed:assert apply_list(f,block)==f
            for g in block:
                states=[apply(x,g) for x in states]
                append_simplified(correction,g)
            macro_count+=1
        assert states[row]==goal
        fixed.add(goal)
    assert states==[r[3] for r in ROWS]
    for i in OLD:assert apply_list(ROWS[i][3],correction)==ROWS[i][3]
    validate(SEED+correction)
    return correction,macro_count

rng=random.Random(20261202)
search_start=time.perf_counter()
trials=[]
best=None
for trial in range(24):
    order=NEW.copy()
    if trial:rng.shuffle(order)
    start_trial=time.perf_counter()
    result=construct_seeded(order)
    elapsed=time.perf_counter()-EXPERIMENT_START
    record={'trial':trial,'row_order':[list(ROWS[i][:2]) for i in order],
            'total_elapsed_seconds':elapsed,'trial_seconds':time.perf_counter()-start_trial,
            'success':result is not None}
    if result is not None:
        correction,macros=result
        record.update(correction_gate_count=len(correction),whole_gate_count=17+len(correction))
        if best is None or len(correction)<len(best[0]):
            best=(correction,macros,trial,elapsed)
    trials.append(record)
    if elapsed>=10:break

receipt={'public_byline':'Dom the Developer','experiment':'Seeded width-3 to width-4 extension',
 'model':'positive-control NOT/CNOT/Toffoli, unit gate count, eight existing wires, no ancilla',
 'operand_width':4,'data_wires':8,'extra_data_wires':0,
 'seed_primitive_gate_count':17,'seed_swap_count':3,'seed_n3_gate_count':8,
 'packing_swaps_before_n3_circuit':SWAPS,
 'old_promised_pairs':6,'new_promised_pairs':9,'fixed_old_products':[ROWS[i][3] for i in OLD],
 'setup_seconds':setup_seconds,'total_experiment_seconds':time.perf_counter()-EXPERIMENT_START,
 'attempted_orders':len(trials),'seed':20261202,'trials':trials,
 'status':'success' if best is not None else 'no circuit found within bounded attempts',
 'unseeded_witness_untouched':True,
 'seed_gate_schedule':[{'target':t,'controls':list(c)} for t,c in SEED],
 'interpretation':'A finite successful correction is not a uniform recurrence complexity theorem.'}
if best is not None:
    correction,macros,trial,elapsed=best
    receipt.update(correction_gate_count=len(correction),whole_gate_count=17+len(correction),
      correction_macro_count=macros,best_trial=trial,total_seconds_to_best=elapsed,
      correction_gate_schedule=[{'target':t,'controls':list(c)} for t,c in correction],
      full_256_state_inverse_verified=True,all_15_promised_pairs_verified=True,
      all_six_old_product_states_fixed_by_correction=True,
      each_macro_checked_on_all_256_states=True)
(ROOT/'seeded-extension.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k not in ['trials','seed_gate_schedule','correction_gate_schedule']},indent=2))
