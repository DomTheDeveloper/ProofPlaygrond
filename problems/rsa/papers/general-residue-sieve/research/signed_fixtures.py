"""Balanced successor-torus fixtures, prime certificates and matched unsigned controls."""
from argparse import ArgumentParser
from fractions import Fraction
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random
from time import perf_counter

from collision_sieve import compact
from projected_sieve import recover as unsigned_recover
from signed_projection import recover as signed_recover

PARAMETERS=((256,31),(512,61),(1024,127),(2048,127),(4096,521),(8192,1279))
WIDTH=256
SEED=23746819


def power(z,e,n):
    a,b=1,0
    x,y=z
    while e:
        if e%2: a,b=(a*x-b*y)%n,(a*y+b*x)%n
        x,y=(x*x-y*y)%n,2*x*y%n
        e//=2
    return a,b


def mersenne(e):
    if e<=2 or any(e%d==0 for d in range(2,isqrt(e)+1)):return False
    r=(1<<e)-1
    z=4
    for _ in range(e-2): z=(z*z-2)%r
    return z==0


def verify_certificate(n,s,t):
    if n<=2 or n%4!=3 or (n+1)%(1<<s) or ((1<<s)-1)**2<=n:return False
    den=t*t+1
    if gcd(den,n)!=1:return False
    try:
        from flint import fmpz
        mod=fmpz(n)
    except ImportError:
        mod=n
    inv=pow(den,-1,n)
    z=((t*t-1)*inv%mod,2*t*inv%mod)
    return (z[0]*z[0]+z[1]*z[1])%n==1 and power(z,(n+1)//2,mod)==(n-1,0)


def certificate(n,s):
    from flint import fmpz
    for t in range(1,513):
        if fmpz(t*t+1).jacobi(n)==-1 and verify_certificate(n,s,t):return t
    raise RuntimeError("no witness in the certificate window")


def candidates(d,H):
    low=3<<(d-2)
    high=1<<d
    flags=bytearray([1])*(high-low)
    flags[::2]=bytes((high-low+1)//2)
    for ell in range(3,4097,2):
        if any(ell%i==0 for i in range(3,isqrt(ell)+1,2)) or H%ell==0:continue
        off=(pow(H,-1,ell)-low)%ell
        flags[off::ell]=bytes((high-low-1-off)//ell+1)
    return (low+i for i,flag in enumerate(flags) if flag)


def generate(bits,e):
    from flint import fmpz
    start=perf_counter()
    assert mersenne(e)
    r=(1<<e)-1
    for d in (15,16):
        s=bits//2-d-e
        H=r<<s
        weights=[]
        for k in candidates(d,H):
            q=k*H-1
            if not fmpz(q).is_probable_prime():continue
            for a in weights:
                p=a*H-1
                if gcd(a,k)!=1 or gcd(p-1,q-1)!=2:continue
                assert bits==(p*q).bit_length() and p<q<2*p
                certs=[dict(weight=w,parameter=certificate(w*H-1,s)) for w in (a,k)]
                return dict(bits=bits,mersenne_exponent=e,two_exponent=s,weights=[a,k],
                            N_hex=hex(p*q),prime_certificates=certs,setup_seconds=perf_counter()-start)
            weights.append(k)
    return dict(bits=bits,status='construction_window_exhausted')


def verify(row):
    e,s=row['mersenne_exponent'],row['two_exponent']
    assert mersenne(e)
    H=((1<<e)-1)<<s
    k,l=row['weights']
    p,q=k*H-1,l*H-1
    assert gcd(p+1,q+1)==H and gcd(p-1,q-1)==2 and gcd(k,l)==1
    assert p*q==int(row['N_hex'],16) and p<q<2*p and (p*q).bit_length()==row['bits']
    for prime,rec in zip((p,q),row['prime_certificates'],strict=True):
        assert rec['weight']*H-1==prime and verify_certificate(prime,s,rec['parameter'])
    return p,q


def verify_solver(row, primes):
    from flint import fmpz
    def val(x):
        return int(x,0) if isinstance(x,str) else int(x)
    p,q=primes
    n=p*q
    mod=fmpz(n)
    rec=row["signed"]
    assert rec["source"]=="torus_vector" and rec["D"]==-1 and rec["J"]==1
    x,y=map(val,rec["seed_xy"])
    inv=pow(x*x+y*y,-1,n)
    point=((x*x-y*y)*inv%n,2*x*y*inv%n)
    assert list(point)==list(map(val,rec["original_point"]))
    projected=power(point,n-1,mod)
    assert list(projected)==list(map(val,rec["projected_point"]))
    points=[power(projected,e,mod) for e in rec["exponents"]]
    assert [list(t) for t in points]==[list(map(val,t)) for t in rec["points"]]
    i=rec["coordinate"]
    diff=(points[0][i]-points[1][i])%n
    assert diff==val(rec["residue"])
    g=gcd(diff,n)
    assert g in primes
    assert all((points[0][j]-points[1][j])%g==0 for j in (0,1))
    assert sorted(map(val,rec["factors"]))==[p,q]
    assert row["unsigned"]["status"]=="bounded_miss"


def run(row):
    start=perf_counter()
    p,q=verify(row)
    row['certificate_replay_seconds']=perf_counter()-start
    n=p*q
    u,v=(p-1)//2,(q-1)//2
    top=WIDTH*WIDTH
    # A local order through top is necessary; condition on a retained projected base.
    bound=min(Fraction(1), Fraction(top*(top+1),2)*(Fraction(1,u)+Fraction(1,v))/(1-Fraction(1,u*v)))
    row['unsigned_projection_bound_negative_log2_floor']=(bound.denominator//bound.numerator).bit_length()-1
    row['unsigned_projected_orders_bits']=[u.bit_length(),v.bit_length()]
    row['signed_projected_orders']=row['weights']
    row['predecessor_gcd']=2
    row['successor_gcd_bits']=gcd(p+1,q+1).bit_length()
    baseline=unsigned_recover(n,max_width=WIDTH,rng=Random(SEED+row['bits']))
    row['unsigned']=compact(baseline)
    result=signed_recover(n,D=-1,max_width=WIDTH,rng=Random(SEED+row['bits']))
    assert result['status']=='factored' and sorted(result['factors'])==[p,q]
    row['signed']=compact(result)
    return row


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--output',type=Path,default=Path(__file__).with_name('signed_fixtures.json'))
    cli.add_argument('--bits',nargs='+',type=int,default=[256,512,1024,2048])
    cli.add_argument('--verify',action='store_true')
    args=cli.parse_args()
    if args.verify:
        rows=json.loads(args.output.read_text())
        for row in rows:
            if 'N_hex' in row: verify_solver(row,verify(row))
        print('Prime certificates, fixture structure, raw projected points, vector coincidences and gcds verified.')
    else:
        rows=[]
        for bits,e in PARAMETERS:
            if bits not in args.bits:continue
            row=generate(bits,e)
            if 'N_hex' in row:run(row)
            rows.append(row)
            args.output.write_text(json.dumps(rows,indent=2)+'\n')
            print(bits,row.get('weights'),row.get('unsigned',{}).get('status'),row.get('signed',{}).get('source'),row.get('signed',{}).get('seconds'),flush=True)
