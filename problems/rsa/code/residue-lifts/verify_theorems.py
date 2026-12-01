#!/usr/bin/env python3
"""Finite theorem audits and public-challenge compressed-index measurements."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt, lcm, prod
import os
from pathlib import Path
import platform
import resource
import statistics
import sys
from time import perf_counter_ns
import tracemalloc

import compressed as C

ROOT = Path(__file__).resolve().parents[4]
OUT = ROOT / 'problems/rsa/artifacts/residue-lifts'


def environment():
    cpu = next((line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                if line.startswith('model name')), 'unknown')
    return {'python':sys.version, 'platform':platform.platform(), 'cpu':cpu,
            'affinity':sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else None,
            'model':'CPython arbitrary precision integers; bit costs stated in the paper',
            'timing':'perf_counter_ns; single process; shared virtual host; no CPU exclusivity'}


def hashes():
    return {name:sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
            for name in ['compressed.py','verify_theorems.py']}


def expansion(rows, modulus):
    counts = Counter()
    for r,m in rows:
        assert modulus % m == 0 and 0 <= r < m
        counts.update(range(r,modulus,m))
    assert max(counts.values(),default=0) <= 1
    return set(counts)


def audit():
    start=perf_counter_ns(); rows_seen=odd_rows=two_rows=pairs=lift_checks=interval_checks=rank_checks=0
    ranges=[]
    for p in [3,5,7,11,13,17,19,23,29,31]:
        e=1
        while p**e <= 1000:
            m=p**e; units=[x for x in range(1,m) if x%p]
            inverses={x:pow(x,-1,m) for x in units}; squares={x*x%m for x in range(m)}
            for n in units:
                actual={(x+n*inverses[x])%m for x in units}
                assert len(actual)==C.odd_count(n,p,e)
                assert actual=={s for s in range(m) if (s*s-4*n)%m in squares}
                cylinders=C.odd_prime_power_cylinders(n,p,e)
                assert actual==expansion(cylinders,m)
                chi=1 if pow(n%p,(p-1)//2,p)==1 else -1
                expected=(p-1)//2 if chi<0 else (p-3)//2+(p-1)*((e-1)//2)+2
                assert len(cylinders)==expected
                assert C.density(cylinders)==Fraction(len(actual),m)
                if e>=2:
                    previous=m//p
                    for parent,count in Counter(s%previous for s in actual).items():
                        d=(parent*parent-4*n)%previous
                        wanted=p if d else (1 if (e-1)%2 else (p+1)//2)
                        assert count==wanted
                        lift_checks+=1
                low=-m//3; high=m+m//2
                wanted=[s for s in range(low,high+1) if s%m in actual]
                assert C.count_interval(cylinders,low,high)==len(wanted)
                assert list(C.iterate(cylinders,low,high))==wanted
                assert abs(Fraction(len(wanted))-len(range(low,high+1))*C.density(cylinders))<len(cylinders)
                interval_checks+=1
                if n==1:
                    for rank in sorted({1,len(wanted)//2+1,len(wanted)}):
                        assert C.select(cylinders,low,high,rank)==wanted[rank-1]
                        rank_checks+=1
                rows_seen+=1;odd_rows+=1;pairs+=len(units)
            ranges.append({'p':p,'e':e,'modulus':m,'unit_rows':len(units)});e+=1
    for e in range(1,11):
        m=2**e; units=list(range(1,m,2)); inverse={x:pow(x,-1,m) for x in units}
        squares={x*x%m for x in range(m)}
        for n in units:
            actual={(x+n*inverse[x])%m for x in units}
            assert len(actual)==C.two_count(n,e)
            cylinders=C.two_power_cylinders(n,e)
            assert expansion(cylinders,m)==actual
            if e>=2:
                assert actual=={s for s in range(0,m,2) if ((s//2)**2-n)%m in squares}
            if e>=3 and n%8==1:
                assert len(cylinders)==2*((e-1)//2)
            rows_seen+=1;two_rows+=1;pairs+=len(units)
        ranges.append({'p':2,'e':e,'modulus':m,'unit_rows':len(units)})
    crt_checks=0
    for n in range(1,211,2):
        if gcd(n,105)>1:continue
        families=[C.two_power_cylinders(n,5),C.odd_prime_power_cylinders(n,3,3),C.odd_prime_power_cylinders(n,5,2)]
        joined=C.combine_cylinders(families)
        for low,high in [(-137,137),(0,1023),(1234,4321)]:
            wanted=[s for s in range(low,high+1) if all(any(s%m==r for r,m in fam) for fam in families)]
            assert C.count_interval(joined,low,high)==len(wanted)
            assert list(C.iterate(joined,low,high))==wanted
            if wanted:
                rank=len(wanted)//2+1
                assert C.select(joined,low,high,rank)==wanted[rank-1]
                rank_checks+=1
            crt_checks+=1
    # A square discriminant modulo a power of 2 alone is not sufficient.
    n=1;m=8;s=0
    assert (s*s-4*n)%m in {x*x%m for x in range(m)}
    assert s not in {(x+n*pow(x,-1,m))%m for x in range(1,m,2)}
    elapsed=perf_counter_ns()-start
    return {'status':'all_passed','environment':environment(),'source_sha256':hashes(),
            'unit_rows':rows_seen,'odd_rows':odd_rows,'two_rows':two_rows,
            'ordered_unit_pairs':pairs,'parent_lift_checks':lift_checks,
            'signed_interval_checks':interval_checks,'crt_interval_checks':crt_checks,
            'rank_checks':rank_checks,'ranges':ranges,'elapsed_ns':elapsed,
            'peak_process_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024,
            'counts_QR_3':[C.odd_count(1,3,e) for e in range(1,11)],
            'counts_QR_5':[C.odd_count(1,5,e) for e in range(1,9)],
            'binary_counterexample':{'N':1,'modulus':8,'false_sum':0}}


def object_bytes(value, seen=None):
    seen=set() if seen is None else seen
    if id(value) in seen:return 0
    seen.add(id(value)); total=sys.getsizeof(value)
    if isinstance(value,(tuple,list,dict)):
        children=value.items() if isinstance(value,dict) else value
        total+=sum(object_bytes(x,seen) for x in children)
    return total


def challenge_inputs():
    entries=[('RSA-280','problems/rsa/witness/pascal-prediction/rsa280.json','N',
              'https://mysterytwister.org/media/challenges/pdf/mtc3-rsa-11-en.pdf'),
             ('RSA-2048','problems/rsa/artifacts/tooth-midpoint/midpoint.json','modulus',
              'https://dev.mysterytwister.org/media/challenges/pdf/mtc3-rsa-38-en.pdf')]
    return [(label,int(json.loads((ROOT/path).read_text())[key]),path,url) for label,path,key,url in entries]


def make_index(n, powers):
    return C.combine_cylinders([C.two_power_cylinders(n,1024)]
                              +[C.odd_prime_power_cylinders(n,p,e) for p,e in powers])


def compressed_benchmark(rounds=3):
    records=[]; targets=[]; started=perf_counter_ns()
    profiles=[('3^1',[(3,1)]),('3^16',[(3,16)]),('3^128',[(3,128)]),
              ('3^1024',[(3,1024)]),('mixed',[(3,16),(5,8),(7,4)])]
    for label,n,input_path,url in challenge_inputs():
        low=isqrt(4*n)+(isqrt(4*n)**2<4*n)
        high=n//3+3  # Safe for a product of distinct odd primes; no balance assumed.
        targets.append({'label':label,'N':str(n),'bits':n.bit_length(),'input_path':input_path,
                        'source_url':url,'input_sha256':sha256(str(n).encode()).hexdigest(),
                        'interval':['ceil(sqrt(4N))','floor(N/3)+3'],
                        'low':str(low),'high':str(high),'balance_assumption':False})
        for profile,powers in profiles:
            trial_records=[]; rows=None
            for repetition in range(rounds):
                start=perf_counter_ns(); rows=make_index(n,powers);setup=perf_counter_ns()-start
                start=perf_counter_ns();count=C.count_interval(rows,low,high);count_time=perf_counter_ns()-start
                rank=(count+1)//2
                start=perf_counter_ns();selected=C.select(rows,low,high,rank);select_time=perf_counter_ns()-start
                start=perf_counter_ns()
                assert C.count_interval(rows,low,selected)==rank
                assert C.count_interval(rows,low,selected-1)==rank-1
                assert selected%2==0 and C.square_mod_prime_power((selected//2)**2-n,2,1024)
                for p,e in powers:assert C.square_mod_prime_power(selected*selected-4*n,p,e)
                disc=selected*selected-4*n; square_root=isqrt(disc)
                is_square=square_root*square_root==disc
                verify=perf_counter_ns()-start
                trial_records.append({'T_build_ns':0,'T_setup_ns':setup,'T_online_count_ns':count_time,
                                      'T_online_select_ns':select_time,'T_verify_ns':verify})
            tracemalloc.start(); traced=make_index(n,powers);C.count_interval(traced,low,high)
            C.select(traced,low,high,rank);_,peak=tracemalloc.get_traced_memory();tracemalloc.stop()
            rho=C.density(rows)
            assert abs(Fraction(count)-(high-low+1)*rho)<len(rows)
            record={'target':label,'profile':profile,'odd_prime_powers':powers,'binary_exponent':1024,
                    'cylinders':len(rows),'density':str(rho),'survivors':str(count),
                    'survivor_count_bits':count.bit_length(),'selected_rank':str(rank),
                    'selected_sum':str(selected),'selected_is_exact_square':is_square,
                    'factorization_obtained':bool(is_square and 1<(selected-square_root)//2<n),
                    'nominal_period_bits':((1<<1024)*prod(p**e for p,e in powers)).bit_length(),
                    'effective_period':str(lcm(*(m for _,m in rows))),
                    'effective_period_bits':lcm(*(m for _,m in rows)).bit_length(),
                    'S_index_python_bytes':object_bytes(rows),
                    'S_index_padded_integer_payload_bytes':sum(2*((m.bit_length()+7)//8) for _,m in rows),
                    'S_peak_tracemalloc_bytes':peak,'timings':trial_records,
                    'median_ns':{key:int(statistics.median(t[key] for t in trial_records))
                                 for key in trial_records[0]}}
            records.append(record)
            print(json.dumps({key:record[key] for key in ['target','profile','cylinders','survivor_count_bits','median_ns','factorization_obtained']}),flush=True)
    return {'status':'all_passed','environment':environment(),'source_sha256':hashes(),
            'rounds':rounds,'shared_index_build_ns':0,
            'accounting':'All N-dependent cylinder construction charged as T_setup. Online=count+select; verification separate. Memory traced in separate untimed pass.',
            'scope':'Exact local-survivor counts and rank selection on public challenge integers. No actual factor sum or factor supplied. No factorization claim.',
            'targets':targets,'records':records,'total_elapsed_ns':perf_counter_ns()-started,
            'peak_process_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024}


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--benchmark',action='store_true')
    parser.add_argument('--rounds',type=int,default=3);parser.add_argument('--cpu',type=int)
    args=parser.parse_args()
    if args.cpu is not None:os.sched_setaffinity(0,{args.cpu})
    OUT.mkdir(parents=True,exist_ok=True)
    result=compressed_benchmark(args.rounds) if args.benchmark else audit()
    name='compressed_benchmark.json' if args.benchmark else 'theorem_checks.json'
    (OUT/name).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'output':name,'rows':result.get('unit_rows'),
                      'elapsed_ns':result.get('elapsed_ns',result.get('total_elapsed_ns'))}))


if __name__=='__main__':main()
