#!/usr/bin/env python3
"""Independent check of the bounded witnesses and explicit obstruction.

This module does not import Z3 or either model-building script.
"""
import json
from math import isqrt
from pathlib import Path

RSA = Path(__file__).resolve().parents[3]
HERE = RSA / "artifacts/reverse-route-followup/packing"

def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

def hamming(a,b):
    return bin(a ^ b).count('1')

def check(name):
    data=json.loads((HERE/(name+'.json')).read_text())
    n=data['operand_width']; bound=2**n
    primes=[p for p in range(bound) if is_prime(p)]
    expected={(p,q) for p in primes for q in primes if p>q}
    assert data['status']=='sat'
    actual={(r['p'],r['q']) for r in data['routes']}
    assert actual==expected and len(actual)==len(data['routes'])
    occupied=set(); next_word={}; terminals=set(); total=0; distances=0
    for r in data['routes']:
        p,q=r['p'],r['q']; root=p*q
        code=q if data['encoding']=='raw' else (data.get('sentinel',0) if q==2 else q-1)
        target=bound*p+code; words=r['words']
        assert r['root']==root and r['target']==target
        assert words[0]==root and words[-1]==target
        assert all(0<=v<bound**2 for v in words)
        assert len(words)==len(set(words)) and occupied.isdisjoint(words)
        occupied.update(words); terminals.add(target)
        for a,b in zip(words,words[1:]):
            change=a^b
            assert change>0 and change & (change-1)==0
            assert a not in next_word
            next_word[a]=b
        d=hamming(root,target)
        extra=2 if name=='separated_5_detour2' and (p,q)==(19,2) else 0
        assert len(words)-1==d+extra
        total+=len(words)-1; distances+=d
    assert terminals.isdisjoint(next_word)
    for r in data['routes']:
        v=r['root']
        for _ in range(len(r['words'])-1):
            v=next_word.get(v,v)
        assert v==r['target'] and next_word.get(v,v)==v
    result=dict(pair_count=len(actual),total_edges=total,
        max_edges=max(len(r['words'])-1 for r in data['routes']),
        occupied_words=len(occupied),hamming_sum=distances)
    assert result==data['verified_statistics']
    return result

def obstruction():
    n=5; b=32; p,q=19,2; root=38; target=608
    primes=[p for p in range(b) if is_prime(p)]
    owners={b*p+(0 if q==2 else q-1):(p,q)
            for p in primes for q in primes if p>q}
    predecessors=[target^(1<<i) for i in range(10)
                  if hamming(root,target^(1<<i))==3]
    assert sorted(predecessors)==[96,544,610,612]
    assert all(v in owners and owners[v]!=(19,2) for v in predecessors)
    assert all(hamming(root,target^(1<<i))>=5 for i in range(10)
               if target^(1<<i) not in predecessors)
    return dict(root=root,target=target,hamming_distance=4,
                forced_minimum_edges=6,
                forbidden_predecessors=[dict(word=v,p=owners[v][0],q=owners[v][1])
                                        for v in sorted(predecessors)])

def sentinel_comparison():
    bound=32
    primes=[p for p in range(bound) if is_prime(p)]
    pairs=[(p,q) for q in primes for p in primes if p>q]
    constants=[c for c in range(bound) if c%2==0 and not is_prime(c+1)]
    assert constants==[0,8,14,20,24,26]
    result=[]
    for c in constants:
        target=lambda p,q:bound*p+(c if q==2 else q-1)
        roots={p*q:(p,q) for p,q in pairs}
        terminals={target(p,q):(p,q) for p,q in pairs}
        assert len(roots)==len(terminals)==55 and roots.keys().isdisjoint(terminals)
        forced=[]
        for p,q in pairs:
            start,stop=p*q,target(p,q); d=hamming(start,stop)
            preds=[stop^(1<<i) for i in range(10) if hamming(start,stop^(1<<i))==d-1]
            if all((v in roots and roots[v]!=(p,q)) or
                   (v in terminals and terminals[v]!=(p,q)) for v in preds):
                owners=[dict(word=v,role='root' if v in roots else 'terminal',
                             pair=list(roots[v] if v in roots else terminals[v]))
                        for v in sorted(preds)]
                assert all(hamming(start,stop^(1<<i))==d+1 for i in range(10)
                           if stop^(1<<i) not in preds)
                forced.append(dict(p=p,q=q,root=start,target=stop,hamming_distance=d,
                                   minimum_edges=d+2,forbidden_predecessors=owners))
        hsum=sum(hamming(p*q,target(p,q)) for p,q in pairs)
        result.append(dict(sentinel=c,hamming_sum=hsum,
                           aggregate_lower_bound=hsum+2*len(forced),
                           forced_detours=forced))
    assert [r['hamming_sum'] for r in result]==[328,326,314,328,328,318]
    assert [r['aggregate_lower_bound'] for r in result]==[330,326,318,328,328,318]
    return result

if __name__=='__main__':
    result={name:check(name) for name in ['raw_4','separated_4','separated_5_detour2','sentinel_26']}
    result['separated_5_obstruction']=obstruction()
    (HERE/'sentinel_comparison.json').write_text(json.dumps(sentinel_comparison(),indent=2)+'\n')
    (HERE/'independent_verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
