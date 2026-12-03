#!/usr/bin/env python3
"""Fixed fresh exact-120-bit N-only factoring cohort; logs all successes AND failures.
By Dom the Developer. Uses known classical QS; not a new method.
Run: python rsa120_publication_replay.py [output.json]
"""
import hashlib, json, math, os, platform, random, resource, sys, time
from sympy import nextprime, isprime
from factor_pair import qs, check_factor
SEED=202612030812
COUNT=6
CONFIG=dict(B=35000,blocks=1200,block_len=16384,max_power=262144,
            log_slack=9,max_relations=3300)
OUT=sys.argv[1] if len(sys.argv)>1 else '/mnt/data/rsa120_publication_replay_results.json'
rng=random.Random(SEED)
def prime60():
    # Select upper 1/4 of 60-bit interval; all products have exactly 120 bits.
    while True:
        candidate=(3 << 58) | rng.getrandbits(58) | 1
        p=int(nextprime(candidate))
        if p.bit_length()==60:
            return p
records=[];t0=time.perf_counter()
for idx in range(COUNT):
    p=prime60();q=prime60()
    while q==p:q=prime60()
    N=p*q
    assert N.bit_length()==120
    start=time.perf_counter()
    d,m=qs(N,**CONFIG)
    elapsed=time.perf_counter()-start
    answer=check_factor(N,d)
    assert (answer is None or (answer==(min(p,q),max(p,q)) and N%answer[0]==0 and N//answer[0]==answer[1]))
    assert isprime(p) and isprime(q)
    row={'case':idx,'N':str(N),'N_bits':120,'N_sha256':hashlib.sha256(str(N).encode()).hexdigest(),
         'solver_received':'N plus fixed public budgets only','recovered':bool(answer),
         'factors':[str(v) for v in answer] if answer else None,
         'factors_prime_independently_checked':bool(isprime(p) and isprime(q)),
         'exact_division_and_multiplication_checked':answer is not None,
         'elapsed_sec':elapsed,'metrics':m}
    records.append(row)
    report={'seed':SEED,'count':COUNT,'generation':'two distinct 60-bit probable primes in [3*2^58,2^60), product exactly 120 bits; sympy.isprime post-run',
            'solver':'classical root-sieved single-polynomial QS with online GF(2) elimination, source factor_pair.py',
            'budget':CONFIG,'software':{'python':sys.version.split()[0], 'platform':platform.platform()},'cases':records,
            'successes_so_far':sum(r['recovered'] for r in records),'cumulative_wall_sec':time.perf_counter()-t0,
            'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    with open(OUT,'w') as f:json.dump(report,f,indent=2)
    print(idx,'120 bits',row['recovered'],'sec',round(elapsed,4),'relations',m.get('relations'),'dependencies',m.get('dependencies'),flush=True)
print('FINAL',len(records),sum(r['recovered'] for r in records),'RSS',report['peak_rss_kib'],flush=True)
