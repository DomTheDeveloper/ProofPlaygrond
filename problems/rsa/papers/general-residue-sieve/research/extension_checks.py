from pathlib import Path
from random import Random
from math import gcd
import json
from extension_sieve import power, recover
from orbit_sieve import exponent_at

ROOT=Path(__file__).resolve().parent
pairs=((11,19),(29,37),(41,71),(59,83),(103,157),(151,193))
rows=[]
for k in (1,2,3,4):
    for p,q in pairs:
        n=p*q
        r=recover(n,k,8,Random(298729+k+n))
        if r['status']=='factored':
            f,z=r['polynomial_low_coefficients'],r['seed_element']
            b=power(tuple(z),n**k-1,f,n)
            assert list(b)==r['projected']
            i,j=r['mark_indices'];w=r['width'];c=r['coordinate']
            x=power(b,exponent_at(i,w),f,n)[c]
            y=power(b,exponent_at(j,w),f,n)[c]
            assert r['residue']==(x-y)%n
            assert gcd(n,r['residue']) in (p,q) and r['factors']==[p,q]
        rows.append(dict(N=n,**r))
(ROOT/'extension_checks.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),sum(r['status']=='factored' for r in rows))
