"""Recheck replay provenance, prime certificates, saturation, and arbitrary-modulus detection."""
import json
from itertools import product
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter
from batch_benchmark import fmpz, layer, primes
from batch_sieve import split_stream

ROOT = Path(__file__).resolve().parent


def verify_arbitrary_moduli():
    total=0
    for n in range(2,49):
        alphabet=(0,1,2,3,n,-1,n//2)
        for t in product(alphabet,repeat=4):
            hit=split_stream(n,t)
            assert bool(hit['factors']) == any(1<gcd(n,x)<n for x in t)
            assert not hit['factors'] or (1<hit['factors'][0] and hit['factors'][0]*hit['factors'][1]==n)
            total+=1
    return total


def check_family():
    out=[]
    for row in json.loads((ROOT/'batch_asymmetric.json').read_text()):
        if row['status']!='tested': continue
        t0=perf_counter()
        p,q=[int(s,16) for s in row['factors_hex']]
        e=p.bit_length()
        assert p==2**e-1 and all(e%d for d in range(2,isqrt(e)+1))
        m=fmpz(p);state=fmpz(4)
        for i in range(e-2):
            state=(state*state-2)%m
        assert state==0
        c=row['certificate'];h,t,a=[c[k] for k in ('h','t','witness_base')]
        assert 0<h<1<<t and h%2 and q==1+(h<<t)
        assert pow(fmpz(a),(q-1)//2,fmpz(q))==q-1
        cert_seconds=perf_counter()-t0
        n=p*q
        witness=int(row['witness_hex'],16)
        assert n==int(row['input_hex'],16) and gcd(witness,n)==p
        assert max(p,q)<2*min(p,q) and row['route']=='one_side'
        mod=fmpz(n)
        # Remove base 2 and its literal residue 2^e-1 from the menu.
        bases=(8,9,25,100)
        exponents=primes((n.bit_length()+1)//2)
        t0=perf_counter()
        result=split_stream(mod,(r for b in bases for r in layer(mod,b,exponents)))
        seconds=perf_counter()-t0
        assert result['route']=='one_side' and gcd(result['witness'],n)==p
        first=(pow(8,e,n)-1)%n
        assert gcd(first,n)==p and first!=p
        out.append(dict(product_bits=n.bit_length(),factor_bits=e,lucas_lehmer_and_proth_seconds=cert_seconds,
                        alternative_bases=bases,alternative_solver_seconds=seconds,
                        alternative_route=result['route'],strict_pooled_crossing=False,actual_nonliteral_residue=hex(first),
                        alternative_aggregate_witness=hex(result['witness'])))
    return out


if __name__=='__main__':
    table=check_family(); checks=verify_arbitrary_moduli()
    payload={'general_modulus_exhaustive_tests':checks,'asymmetric_variants':table}
    (ROOT/'batch_verification.json').write_text(json.dumps(payload,indent=2)+'\n')
    print(checks)
    for r in table:
        print(r['product_bits'],r['alternative_route'],r['alternative_solver_seconds'],r['lucas_lehmer_and_proth_seconds'])
