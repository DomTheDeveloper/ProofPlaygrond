"""Balanced controls with a single covered side across a fixed public short-order spectrum."""
import argparse
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
from time import perf_counter
from batch_benchmark import layer, primes, fmpz
from batch_sieve import split_stream

ROOT=Path(__file__).resolve().parent


def make_cofactor(bits, seconds):
    # Odd coefficients in [2^18,2^19) give the specified length and ratio <2
    # against the large Mersenne factor. All coefficients fit Proth's range.
    t=bits-19
    first=(1<<18)+1
    size=1<<17
    odd=bytearray(b'\1'*size)
    for r in primes(30000)[1:]:
        x=(-pow(pow(2,t,r),-1,r))%r
        i=(x-first)*pow(2,-1,r)%r
        if i<size: odd[i::r]=bytes((size-1-i)//r+1)
    start=perf_counter()
    attempted=0
    for i,keep in enumerate(odd):
        if not keep: continue
        h=first+2*i
        q=(fmpz(h)<<t)+1
        attempted+=1
        if perf_counter()-start > seconds: return None, {'timeout':seconds,'candidates_tested':attempted-1}
        if not q.is_probable_prime(): continue
        for base in primes(150):
            if pow(fmpz(base),(q-1)//2,q)==q-1:
                assert (fmpz(1)<<t)**2>q and h%2 and h<1<<t
                return int(q),dict(h=h,t=t,witness_base=base,candidates_tested=attempted,search_seconds=perf_counter()-start)
    raise ValueError('Proth search range exhausted')


def bench(p,budget):
    bits=p.bit_length()
    start=perf_counter()
    q,certificate=make_cofactor(bits,budget)
    if q is None:
        return dict(factor_bits=bits,status='cofactor_construction_timeout',certificate=certificate)
    assert p!=q and max(p,q)<2*min(p,q)
    n=p*q;mod=fmpz(n)
    # This public upper bound is the same function of N for every test case.
    exponents=primes((n.bit_length()+1)//2)
    bases=(2,3,5,10)
    start=perf_counter()
    hit=split_stream(mod,(r for base in bases for r in layer(mod,base,exponents)))
    elapsed=perf_counter()-start
    if hit['route']=='miss':
        side=None
    else:
        assert hit['factors']==sorted((p,q))
        side='Mersenne' if gcd(hit['witness'],mod)==p else 'Proth'
    return dict(product_bits=n.bit_length(),factor_bits=bits,status='tested',
                input_hex=hex(n),factors_hex=[hex(p),hex(q)],prime_exponent_limit=(n.bit_length()+1)//2,
                exponent_count=len(exponents),bases=list(bases),route=hit['route'],side=side,
                witness_hex=hex(hit['witness']) if hit['witness'] else None,solver_seconds=elapsed,
                retained=hit['retained'],gcd_calls=hit['gcd_calls'],certificate=certificate)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--exponents',type=int,nargs='+',default=[521,1279,2203,4423,9689])
    cli.add_argument('--setup-seconds',type=int,default=60)
    cli.add_argument('--out',type=Path,default=ROOT/'batch_asymmetric.json')
    args=cli.parse_args();rows=[]
    for r in args.exponents:
        y=bench((1<<r)-1,args.setup_seconds)
        rows.append(y)
        args.out.write_text(json.dumps(rows,indent=2)+'\n')
        print(r,y['status'],y.get('route'),y.get('solver_seconds'),y['certificate'].get('search_seconds'),flush=True)
