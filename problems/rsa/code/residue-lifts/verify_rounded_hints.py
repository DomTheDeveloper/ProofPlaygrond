"""Reproducible finite checks; factor labels generate hints, never enter decoders."""
import argparse
import hashlib
import itertools
import json
import math
import os
import platform
import resource
import time
from pathlib import Path
from rounded_hints import (candidate_bound, floor_root, rounded_hint_interval,
                           recover_unique_pair, rounded_hint_interval_bisect)


def isprime(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))


def run():
    start=time.perf_counter()
    families=[(1,-1,k) for k in range(2,7)]+[(3,1,2),(3,2,2),(2,1,2)]
    odd_pairs=list(itertools.combinations(range(1,258,2),2))
    exact=[]
    for a,b,k in families:
        maximum=0
        witness=None
        for q,p in odd_pairs:
            n=p*q
            hint=floor_root(a*p**k+b*q**k,k)
            lo,hi=rounded_hint_interval(n,hint,alpha=a,beta=b,degree=k)
            assert (lo,hi)==rounded_hint_interval_bisect(n,hint,alpha=a,beta=b,degree=k)
            assert lo<=p<=hi
            count=hi-lo+1
            assert count<=candidate_bound(alpha=a,beta=b,degree=k)
            if candidate_bound(alpha=a,beta=b,degree=k)==1:
                assert recover_unique_pair(n,hint,alpha=a,beta=b,degree=k)==(p,q)
            if candidate_bound(alpha=a,beta=b,degree=k,stride=2)==1:
                assert recover_unique_pair(n,hint,alpha=a,beta=b,degree=k,odd_only=True)==(p,q)
            if count>maximum:
                maximum=count
                witness=dict(N=n,p=p,q=q,hint=hint,L=lo,U=hi)
        exact.append(dict(alpha=a,beta=b,degree=k,cases=len(odd_pairs),
                          bound=candidate_bound(alpha=a,beta=b,degree=k),
                          odd_bound=candidate_bound(alpha=a,beta=b,degree=k,stride=2),
                          maximum=maximum,witness=witness))
    approximate_checks=0
    selected=odd_pairs[::53]
    for a,b,k in families:
        for q,p in selected:
            n=p*q
            hint=floor_root(a*p**k+b*q**k,k)
            for e in [0,1,2,7,31]:
                for estimate in sorted({hint-e,hint,hint+e}):
                    lo,hi=rounded_hint_interval(n,estimate,e,alpha=a,beta=b,degree=k)
                    assert (lo,hi)==rounded_hint_interval_bisect(n,estimate,e,alpha=a,beta=b,degree=k)
                    assert lo<=p<=hi
                    assert hi-lo+1<=candidate_bound(e,alpha=a,beta=b,degree=k)
                    first_odd=lo+(1-lo)%2
                    odd_count=max(0,(hi-first_odd)//2+1)
                    assert odd_count<=candidate_bound(e,alpha=a,beta=b,degree=k,stride=2)
                    # Independently certify both strict-bin edges by powers.
                    lower,upper=estimate-e,estimate+e+1
                    def ge(x,t):
                        return t<=0 or a*x**(2*k)+b*n**k >= t**k*x**k
                    assert ge(lo,lower)
                    assert not ge(hi,upper)
                    if lo>math.isqrt(n)+1:
                        assert not ge(lo-1,lower)
                    if hi<n:
                        assert ge(hi+1,upper)
                    approximate_checks+=1
    prime_pairs=[(3,5),(17,19),(101,103),(193,197),(251,257),(991,997),
                 (65519,65521),(104723,104729)]
    assert all(isprime(p) and isprime(q) for q,p in prime_pairs)
    prime_checks=0
    for q,p in prime_pairs:
        for a,b,k in families:
            hint=floor_root(a*p**k+b*q**k,k)
            lo,hi=rounded_hint_interval(p*q,hint,alpha=a,beta=b,degree=k)
            assert lo<=p<=hi
            prime_checks+=1
    # Large exact integer controls; no assertion that these factors are primes.
    large=[]
    for factor_bits in [64,256,1024]:
        q=(3<<(factor_bits-2))+12345
        for family,p in [('close',q+2),('separated',q*6//5|1)]:
            n=p*q
            for a,b,k in [(1,-1,2),(1,-1,6),(3,1,2)]:
                hint=floor_root(a*p**k+b*q**k,k)
                t0=time.perf_counter_ns()
                result=recover_unique_pair(n,hint,alpha=a,beta=b,degree=k)
                elapsed=time.perf_counter_ns()-t0
                assert result==(p,q)
                t0=time.perf_counter_ns()
                reference=rounded_hint_interval_bisect(n,hint,alpha=a,beta=b,degree=k)
                reference_elapsed=time.perf_counter_ns()-t0
                assert reference==(p,p)
                large.append(dict(N=str(n),p=str(p),q=str(q),N_bits=n.bit_length(),
                                  family=family,alpha=a,beta=b,degree=k,
                                  hint=str(hint),decode_ns=elapsed,
                                  reference_interval_ns=reference_elapsed))
    minima=[]
    for k in range(2,11):
        row=[]
        for beta in range(1,9):
            alpha=beta+1
            while (alpha-beta)**k<(alpha+beta)**(k-1):
                alpha+=1
            row.append(dict(beta=beta,minimum_alpha=alpha))
        minima.append(dict(degree=k,minima=row))
    cpu='unknown'
    for line in Path('/proc/cpuinfo').read_text().splitlines():
        if line.startswith('model name'):
            cpu=line.split(':',1)[1].strip()
            break
    sources={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
             for name in ['rounded_hints.py','verify_rounded_hints.py']}
    return dict(
        scope='Finite checks of proved reductions; no N-only hint-generation algorithm is supplied.',
        labels='Factors generate input hints and certify returned pairs; no decoder receives factors.',
        odd_positive_factor_limit=257,odd_positive_pairs=len(odd_pairs),
        exact=exact,total_exact_intervals=len(odd_pairs)*len(families),
        total_approximate_intervals=approximate_checks,
        known_prime_pairs=prime_pairs,known_prime_interval_checks=prime_checks,
        large_integer_controls=large,
        derivative_at_least_one_minima=minima,
        sources_sha256=sources,
        environment=dict(python=platform.python_version(),platform=platform.platform(),cpu=cpu,
                         logical_cpus=os.cpu_count(),single_process=True,pinned=False),
        elapsed_seconds=time.perf_counter()-start,
        peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('rounded-verification.json'))
    args=parser.parse_args()
    result=run()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['odd_positive_pairs','total_exact_intervals',
                                         'total_approximate_intervals','known_prime_interval_checks',
                                         'elapsed_seconds','peak_rss_bytes']}))
