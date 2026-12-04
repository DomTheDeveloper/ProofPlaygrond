"""Replay published residues, Proth witnesses, and probability values; requires python-flint."""
import json
from math import gcd, prod
from pathlib import Path
from flint import fmpz
from divisor_balanced import axes
from divisor_lattice import success_rate

ROOT=Path(__file__).resolve().parent


def get(file):
    return json.loads((ROOT/file).read_text())


def integer(r):
    return int(r,16) if isinstance(r,str) else r


def witness(n,a,L,rec):
    e=integer(rec["exponent"])
    z=integer(rec["residue"])
    assert rec["status"]=="split_projection" and L%e==0
    assert pow(fmpz(a),e,fmpz(n))-1==z
    g=gcd(n,z)
    assert 1<g<n and g==integer(rec["factor"])
    return g


def main():
    small=get('divisor_balanced.json')+get('divisor_extension.json')
    verified=0
    for row in small:
        certified=[]
        for c in row['certificates']:
            k,h,w=c["k"],c["h"],c["witness"]
            assert k%2==1 and 0<k<2**h
            p=k*2**h+1
            assert pow(fmpz(w),(p-1)//2,fmpz(p))==p-1
            certified.append(p)
        p,q=sorted(certified); n=p*q
        assert p<q<2*p and hex(n)==row['N_hex']
        f=axes(n.bit_length()); L=prod(r**v for r,v in f.items())
        assert L%(p-1)==L%(q-1)==0
        rate=success_rate(p,q,f)
        assert [hex(rate.numerator),hex(rate.denominator)]==row["probability_fraction_hex"]
        for rec in row["rows"]:
            assert witness(n,rec["base"],L,rec) in (p,q)
            verified+=1
    catalog=get('divisor_large.json')
    L=prod(int(r)**v for r,v in catalog["factored_envelope"].items())
    for row in catalog["rows"]:
        p,q=[2**k-1 for k in row["mersenne_exponents"]]
        n=p*q; rec=row["output"]
        assert pow(fmpz(2),L,fmpz(n))==1 and witness(n,2,L,rec) in (p,q)
        verified+=1
    from fractions import Fraction
    t=1000000000000000000000000278323
    p,q=2*t+1,6*t+1
    assert all(fmpz(r).is_prime() for r in (t,p,q))
    assert success_rate(p,q,{2:1,t:1})-Fraction(5,6)==Fraction(t-1,3*t*t)
    print(f"{verified} divisor-lattice witnesses, {len(small)*2} Proth certificates, and {len(small)} exact probability records verified")


if __name__=="__main__":
    main()
