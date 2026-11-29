"""Exact integer-polynomial exclusion certificates for public bisection cuts.

Checking the saved polynomials uses only Python's standard library. Producing
them additionally uses python-flint for integer lattice basis reduction.
"""

from math import comb, gcd, isqrt
from pathlib import Path
import json
from center import primes_through


def first_row_values(middle, n, exponent, dim, i):
    power = min(i, exponent)
    shift = i - power
    content = n**(exponent-power)
    return [comb(power,j-shift)*middle**(power-j+shift)*content
            if shift <= j <= i else 0 for j in range(dim)]


def no_roots_mod(polynomials, prime):
    for z in range(prime):
        for row in polynomials:
            value=0
            for c in reversed(row):
                value=(value*z+c)%prime
            if value:
                break
        else:
            return False
    return True


def verify(n, receipt):
    middle=int(receipt['middle']); radius=1<<receipt['radius_exponent']; k=receipt['power']
    if (middle-radius)**2<n or middle-radius<=0:
        raise ValueError('certificate extends outside the larger-factor range')
    rows=[[int(a) for a in row] for row in receipt['polynomials']]
    for row in rows:
        # Coefficients in Y = middle + X are the coefficients of P(Y-middle).
        for j in range(k):
            c=sum(comb(i,j)*(-middle)**(i-j)*row[i] for i in range(j,len(row)))
            assert c % n**(k-j)==0
        assert sum(abs(c)*radius**i for i,c in enumerate(row))**2 < n**k
    p=receipt['prime']
    assert p in primes_through(p) and no_roots_mod(rows,p)
    return True


def produce(n, middle, exponent, radius_bits):
    from flint import fmpz_mat
    dim=2*exponent+1
    radius=1<<radius_bits
    basis=fmpz_mat([[val*radius**j for j,val in enumerate(first_row_values(middle,n,exponent,dim,i))]
                    for i in range(dim)])
    reduced=basis.lll()
    polynomials=[]
    for i in range(dim):
        scaled=[int(reduced[i,j]) for j in range(dim)]
        if sum(abs(c) for c in scaled)**2>=n**exponent:
            continue
        row=[]
        for j,c in enumerate(scaled):
            value,rem=divmod(c,radius**j)
            assert not rem
            row.append(value)
        polynomials.append(row)
        for prime in primes_through(127):
            if no_roots_mod(polynomials,prime):
                cert=dict(middle=str(middle), radius_exponent=radius_bits,power=exponent,prime=prime,
                          polynomials=[[str(c) for c in r] for r in polynomials])
                assert verify(n,cert)
                return cert
    raise ArithmeticError(f'no exclusion certificate at exponent={exponent}, radius_bits={radius_bits}')


if __name__=='__main__':
    import argparse,sys
    # Decimal coefficients can exceed the default 4,300-digit JSON conversion limit.
    if hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(200000)
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode',choices=['make','check']);ap.add_argument('--address',default='')
    ap.add_argument('--power',type=int,default=4);ap.add_argument('--bits',type=int,default=445)
    ap.add_argument('--file',type=Path)
    args=ap.parse_args()
    n=int(json.loads(Path(__file__).with_name('number-15.json').read_text())['n'])
    lo=isqrt(n-1)+1;hi=(1<<1024)-1
    for s in args.address:
        mid=(lo+hi)//2
        if s=='L':hi=mid
        elif s=='R':lo=mid+1
        else:raise ValueError('addresses contain L and R')
    if args.mode=='make':print(json.dumps(produce(n,(lo+hi)//2,args.power,args.bits),indent=2))
    else:
        data=json.loads(args.file.read_text());assert int(data['middle'])==(lo+hi)//2
        print(verify(n,data))
