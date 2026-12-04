"""Compare unary and strict base layers on a previously studied published-prime fixture."""
import json
from math import gcd
from pathlib import Path
from time import perf_counter
from batch_benchmark import layer, primes, fmpz
from batch_sieve import split_stream


def main():
    p,q=2**3217-1,(10**49081-1)//9
    mod=fmpz(p*q)
    exponents=primes(65536)
    rows=[]
    for base in (2,3,5,10):
        start=perf_counter()
        hit=split_stream(mod,layer(mod,base,exponents))
        seconds=perf_counter()-start
        if hit['factors']:
            assert hit['factors']==[p,q]
            side='Mersenne' if gcd(hit['witness'],mod)==p else 'repunit'
        else:
            side=None
        rows.append(dict(base=base,retained=hit['retained'],gcd_calls=hit['gcd_calls'],
                         route=hit['route'],side=side,seconds=seconds))
    print(json.dumps(dict(bits=(p*q).bit_length(),prime_exponents=len(exponents),rows=rows),indent=2))


if __name__=='__main__':
    main()
