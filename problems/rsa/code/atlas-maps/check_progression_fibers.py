"""Compare the actual progression path with scalar enumeration and the public solve entry point."""
from itertools import combinations
from math import isqrt
from pathlib import Path
from random import Random
from time import perf_counter
import json
import platform
import resource
import subprocess
import sys

from bench_power_fibers import gold
from geniustree import solve
from power_congruences import dyadic_half_sum
from power_fiber_search import EXTENDED_PRIMES, HalfSumIndex
from progression_fibers import ProgressionIndex, search_progressions


def check():
    rng = Random(30261189)
    rows = cells = bands = examined = completed = 0
    # Check each wide-prime implementation against integer enumeration, including
    # tangent and nonunit rows and periods longer than a 4096-position block.
    wide_cells = 0
    for prime in EXTENDED_PRIMES:
        m = prime**2
        square = {u*u % m for u in range(m)}
        shared = HalfSumIndex((prime,), dyadic=False)
        residue_rows = {0, prime, m-prime, 1, m-1, (prime+1)**2 % m}
        residue_rows.update(rng.randrange(m) for _ in range(10))
        for r in sorted(residue_rows):
            prepared = shared.prepare(r)
            for start,count in ((m-1,61),(m+13,4096),(10**14+prime,257)):
                expected = sum(1 << i for i in range(count) if ((start+i)**2-r) % m in square)
                assert shared.block(prepared,start,count) == expected, (prime,r,start)
                wide_cells += count
    rng = Random(30261189)
    for primes in ((), (3,), (5,7), (3,5,7,11,13)):
        qrs = [(p*p,{a*a%(p*p) for a in range(p*p)}) for p in primes]
        for lanes in (1,8,256):
            idx=ProgressionIndex(iter(primes),width=17,max_lanes=lanes,short_blocks=0)
            for _ in range(36):
                n=rng.randrange(3,2**48)|1
                lo=rng.randrange(0,10**12)
                hi=lo+rng.randrange(0,1100)
                ranked,meta=idx.setup(n,(0,1,lo,hi),None)
                assert meta['lanes']<=lanes
                actual=list(ranked.candidates(lo,hi,False))
                expected=[a for a in range(lo,hi+1) if dyadic_half_sum(n,a)
                          and all((a*a-n)%m in qr for m,qr in qrs)]
                assert actual==expected
                for _ in range(5):
                    a,b=sorted((rng.randint(lo,hi),rng.randint(lo,hi)))
                    assert ranked.count_through(b)-ranked.count_through(a-1)==sum(a<=v<=b for v in expected)
                    assert list(ranked.candidates(a,b,True))==[v for v in reversed(expected) if a<=v<=b]
                    bands+=1
                rows+=1
                cells+=hi-lo+1
    primes=[k for k in range(2,180) if all(k%j for j in range(2,isqrt(k)+1))]
    idx=ProgressionIndex((3,5,7,11,13),width=9,short_blocks=0)
    for q,p in combinations(primes,2):
        for z,h in ((0,0),(1,1),(16,256)):
            n=q*p
            r=search_progressions(n,2,180,max_squares=z,max_blocks=h,shared=idx,trace=True)
            ref=gold(n,p,2,180) if q!=2 else []
            assert all(i<len(ref) and x==ref[i][0] and (d is None or d==ref[i][1])
                       for i,(x,d) in enumerate(r['trace']))
            assert r['square_tests']<=z and r['blocks']<=h
            if r['pair']:
                assert r['pair']==(q,p)
                completed+=1
            if (z,h)==(16,256):
                assert r['pair']==(q,p)
            examined+=1
    profile=solve(77,sieve_index_limit=0,minus3_blocks=0)
    assert profile['power_sum_congruences']['squared_factor_coordinates']=={'modulus':5760,'sum_squared':324,'gap_squared':16}
    assert 'tooth_search' not in profile
    opts=['--sieve-index-limit','0','--minus3-blocks','0','--tooth-bounds','5','20','--power-degree','2',
          '--power-degree','6','--crossing-modulus','9','--sum-window','16','20','--tooth-trace','--tooth-max-squares','0']
    cli=json.loads(subprocess.check_output([sys.executable,str(Path(__file__).with_name('geniustree.py')),'77',*opts]))
    api=solve(77,sieve_index_limit=0,minus3_blocks=0,tooth_bounds=(5,20),power_degrees=(2,6),
              crossing_moduli=(9,),sum_window=(16,20),tooth_trace=True,tooth_max_squares=0)
    def arithmetic_result(value):
        # Timings, Python object sizes and cold-cache observations describe
        # different executions (key-sharing changes instance-dictionary size).
        # Compare every arithmetic result, option, work counter and certificate.
        if isinstance(value,dict):
            return {k:arithmetic_result(v) for k,v in value.items()
                    if k not in ('timings','index_built_this_call','plan_cold',
                                 'index_reachable_bytes','retained_working_bytes')
                    and not k.endswith('_seconds')}
        if isinstance(value,list):
            return [arithmetic_result(v) for v in value]
        return value
    assert arithmetic_result(cli)==arithmetic_result(json.loads(json.dumps(api)))
    assert cli['tooth_search']['pair']==[7,11] and cli['factors']==[7,11]
    assert cli['power_sum_congruences']['powers']['6']['power_sum_residue']==(7**6+11**6)%cli['power_sum_congruences']['powers']['6']['max_unit_modulus']
    n=577208518057
    start=perf_counter()
    worked=solve(n,sieve_index_limit=0,minus3_blocks=0,two_square_steps=0,
                 tooth_bounds=(2**19,2**20-1),tooth_trace=True)
    profile_elapsed=perf_counter()-start
    r=search_progressions(n,2**19,2**20-1,trace=True)
    assert r['pair']==(687473,839609) and r['square_tests']==0 and len(r['trace'])==18
    assert worked['tooth_search']==r
    compact_size=len(json.dumps(worked,separators=(',',':')).encode())
    return dict(worked_full_profile_elapsed_s=profile_elapsed,worked_full_profile_json_bytes=compact_size,
                worked_full_profile_model='Shared tooth index warm from the small CLI/API test, optional prime index and norm/two-square budgets zero; complete pre-existing atlas plus new measurements is timed.',
                wide_prime_scalar_cells=wide_cells,random_domains=rows,scalar_positions=cells,rank_and_reverse_ranges=bands,small_budget_trials=examined,
                verified_small_completions=completed,api_cli_agreement=True,worked_example=r)


if __name__=='__main__':
    start=perf_counter()
    result=check()
    result.update(elapsed_s=perf_counter()-start,python=platform.python_version(),
                  peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print(json.dumps(result,indent=2))
