#!/usr/bin/env python3
"""Bounded exact synthesis on toy prime-pair promises. Dom the Developer."""
import argparse
import hashlib
import itertools
import json
import platform
import resource
import time
from pathlib import Path

import z3

ROOT=Path(__file__).resolve().parent

def primes_below(limit):
    return [p for p in range(2,limit)
            if all(p%d for d in range(2,int(p**0.5)+1))]

def instances(n):
    ps=primes_below(1<<n)
    return [(p,q, (p<<n)|q,p*q) for i,p in enumerate(ps) for q in ps[:i]]

def make_solver(n,depth,timeout_ms):
    w=2*n
    rows=instances(n)
    s=z3.Solver()
    s.set(timeout=timeout_ms)
    target=[z3.BitVec(f't_{i}',w) for i in range(depth)]
    controls=[z3.BitVec(f'c_{i}',w) for i in range(depth)]
    state=[[z3.BitVec(f'x_{i}_{r}',w) for r in range(len(rows))]
           for i in range(depth+1)]
    for r,(_,_,packed,prod) in enumerate(rows):
        s.add(state[0][r]==packed,state[depth][r]==prod)
    for i in range(depth):
        t,c=target[i],controls[i]
        s.add(t!=0, t&(t-1)==0, t&c==0)
        # Clearing the lowest set bit twice yields zero iff popcount <= 2.
        c1=c&(c-1)
        c2=c1&(c1-1)
        s.add(c2==0)
        for r in range(len(rows)):
            x=state[i][r]
            s.add(state[i+1][r]==x^z3.If(x&c==c,t,z3.BitVecVal(0,w)))
        if i:
            # An optimal circuit cannot contain adjacent identical involutions.
            s.add(z3.Or(target[i]!=target[i-1],controls[i]!=controls[i-1]))
    return s,target,controls,rows

def run(n,depth,timeout_ms,proof):
    if proof: z3.set_param(proof=True)
    root=ROOT/f'n{n}'
    root.mkdir(exist_ok=True)
    start=time.perf_counter()
    s,target,controls,rows=make_solver(n,depth,timeout_ms)
    encoding_seconds=time.perf_counter()-start
    smt=s.to_smt2()
    filename=root/f'depth-{depth:02d}.smt2'
    filename.write_text(smt)
    start=time.perf_counter()
    answer=s.check()
    solve_seconds=time.perf_counter()-start
    result={'operand_width':n,'data_wires':2*n,'promised_pairs':len(rows),
            'depth':depth,'result':str(answer),'z3_version':z3.get_version_string(),
            'timeout_ms':timeout_ms,'encoding_seconds':encoding_seconds,
            'solve_seconds':solve_seconds,'proof_enabled':proof,
            'smt2_sha256':hashlib.sha256(smt.encode()).hexdigest(),
            'statistics':str(s.statistics()),
            'platform':platform.platform()}
    result['process_peak_rss_kib_linux_after_solve']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if answer==z3.sat:
        m=s.model()
        gates=[]
        for t,c in zip(target,controls):
            tm,cm=m[t].as_long(),m[c].as_long()
            gates.append({'target':tm.bit_length()-1,
                          'controls':[i for i in range(2*n) if cm&(1<<i)]})
        result['gates']=gates
        traces=[]
        for p,q,x,out in rows:
            trace=[x]
            for g in gates:
                if all(x&(1<<i) for i in g['controls']): x^=1<<g['target']
                trace.append(x)
            if x!=out: raise RuntimeError('model failed independent gate replay')
            traces.append({'p':p,'q':q,'states':trace})
        result['traces']=traces
    elif answer==z3.unsat and proof:
        try:
            proof_text=s.proof().sexpr()
            (root/f'depth-{depth:02d}.z3-proof').write_text(proof_text+'\n')
            result['proof_bytes']=len(proof_text.encode())
            result['proof_sha256']=hashlib.sha256(proof_text.encode()).hexdigest()
            result['proof_status']='Z3 proof recorded; not independently proof checked'
        except z3.Z3Exception as error:
            result['proof_error']=str(error)
    elif answer==z3.unknown:
        result['reason_unknown']=s.reason_unknown()
    (root/f'depth-{depth:02d}.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--width',type=int,choices=[2,3,4],required=True)
    p.add_argument('--depth',type=int,required=True)
    p.add_argument('--timeout-ms',type=int,default=40000)
    p.add_argument('--proof',action='store_true')
    a=p.parse_args()
    if not 0<=a.depth<=30: p.error('depth must be 0..30')
    if a.proof and (a.width>3 or a.depth>6):
        p.error('Raw proof serialization is bounded to widths <=3 and depths <=6; use saved SMT2 replay and independent enumeration at greater depth.')
    run(a.width,a.depth,a.timeout_ms,a.proof)
