"""Generate certified balanced semiprimes with a common large odd divisor in p-1 and q-1."""
import argparse
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random
from time import perf_counter
from flint import fmpz

from collision_sieve import compact
from projected_sieve import recover

SEED=639917


def check_mersenne(e):
    if e < 3 or any(e%a==0 for a in range(2,isqrt(e)+1)):
        raise ValueError("odd prime exponent required")
    r=(1<<e)-1
    t=fmpz(4)
    mod=fmpz(r)
    for _ in range(e-2):
        t=(t*t-2)%mod
    if t:
        raise ArithmeticError("Lucas-Lehmer check failed")
    return r


def candidates(r,s):
    # The first eligible dyadic band containing at least two certified primes is used.
    # Starting at 2048 fixes the profile before any generation or N-only search.
    counts=dict(bands=0,candidates=0,probable=0,proth_powers=0)
    for low in (2048,4096,8192,16384,32768):
        counts["bands"]+=1
        hits=[]
        for k in range(low+1,2*low,2):
            n=(r*k<<s)+1
            if r*k >= 1<<s: raise ValueError("Proth coefficient too large")
            counts["candidates"]+=1
            if not fmpz(n).is_probable_prime(): continue
            counts["probable"]+=1
            for a in range(2,65537):
                counts["proth_powers"]+=1
                if pow(fmpz(a),(n-1)//2,fmpz(n))==n-1:
                    hits.append((k,n,a))
                    break
            else: raise ArithmeticError("unresolved probable prime")
            if len(hits)==2: return hits,counts,low
    raise ArithmeticError("generation exhausted")


def number(v):
    return int(v,0) if isinstance(v,str) else v


def verify(row):
    e=row['mersenne_exponent']; r=check_mersenne(e); s=e+16
    factors=[]
    for h in row["certificates"]:
        n=(h['k']*r<<s)+1
        assert 0<h['k']*r<1<<s and h['k']%2 and n==int(h['prime'],0)
        assert pow(fmpz(h['a']),(n-1)//2,fmpz(n))==n-1
        factors.append(n)
    p,q=factors
    n=p*q; sol=row['solution']
    assert n==int(row['N'],0) and p<q<=2*p
    assert sol['status']=='factored'
    z=number(sol['projected_base']); base=number(sol['base']); h=sol['exponent']
    assert sorted(map(number,sol['factors']))==[p,q]
    assert pow(fmpz(base),n-1,fmpz(n))==z
    assert (pow(fmpz(z),h,fmpz(n))-1)%n==number(sol['residue'])
    assert 0<number(sol['residue'])<n and gcd(n,number(sol['residue'])) in (p,q)
    return True


def run(e):
    t=perf_counter();r=check_mersenne(e);ll=perf_counter()-t
    s=e+16
    t=perf_counter();hits,counts,band=candidates(r,s);gen=perf_counter()-t
    (k,p,a),(l,q,b)=hits
    n=p*q
    t=perf_counter(); sol=recover(n,max_width=256,rng=Random(SEED+e));online=perf_counter()-t
    assert sol['source']=='projected_orders'
    assert gcd(n-1,p-1)==gcd(n-1,q-1)==(r*gcd(k,l)<<s)
    assert sorted(sol['factors'])==[p,q]
    z=sol['projected_base']; h=sol['exponent']
    assert 0<pow(fmpz(z),h,fmpz(n))-1<n
    assert gcd(n,sol['residue']) in (p,q)
    row=dict(bits=n.bit_length(),N=hex(n),mersenne_exponent=e,shift=s,band=[band,2*band],
        certificates=[dict(k=k,prime=hex(p),a=a),dict(k=l,prime=hex(q),a=b)],
        generation_counts=counts,lucas_lehmer_seconds=ll,prime_generation_seconds=gen,
        online_seconds=online,projected_image_orders=[k//gcd(k,l),l//gcd(k,l)],seed=SEED+e,solution=sol)
    t=perf_counter();assert verify(row);row['independent_replay_seconds']=perf_counter()-t
    return row


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--exponents',type=int,nargs='+',default=[127,521,1279,2203])
    ap.add_argument('--output',type=Path,default=Path(__file__).with_name('rough_projection.json'))
    ap.add_argument('--verify',action='store_true')
    args=ap.parse_args()
    if args.verify:
        rows=json.loads(args.output.read_text())['rows']
        assert all(verify(row) for row in rows)
        print(f'{len(rows)} Lucas-Lehmer tests, {2*len(rows)} Proth certificates and {len(rows)} projected witnesses verified')
        raise SystemExit(0)
    rows=[]
    for e in args.exponents:
        row=run(e);rows.append(compact(row))
        args.output.write_text(json.dumps(dict(seed=SEED,rows=rows),indent=2)+'\n')
        sol=row['solution']
        print(e,row['bits'],row['projected_image_orders'],row['generation_counts'],round(row['prime_generation_seconds'],4),round(row['online_seconds'],4),sol['rounds'][-1]['width'],flush=True)
