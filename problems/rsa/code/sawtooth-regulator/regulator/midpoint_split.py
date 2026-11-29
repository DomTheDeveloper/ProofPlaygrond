"""Bounded, product-only search for distinct prime factors via a Pell midpoint."""
from argparse import ArgumentParser
from dataclasses import asdict
from json import dumps
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter
from midpoint import factor_from_multiple
from relations import search


DEFAULT_MULTIPLIERS = (1,3,5,7,11,15)


def split(n, bound=6500, span=2_000_000, multipliers=DEFAULT_MULTIPLIERS, *,
          single_large=True, keep_certificate=False):
    if n<4 or bound<3 or span<1:
        raise ValueError('supply a composite n >= 4, prime bound >= 3 and positive span')
    root = isqrt(n)
    out = dict(n=n, bound=bound, span=span, trials=[])
    if n%2 == 0 or root*root == n:
        f = 2 if n%2==0 else root
        return dict(out, factors=sorted((f,n//f)), method='parity or exact square')
    for t in multipliers:
        if t<=0 or t%2==0 or any(t%(p*p)==0 for p in range(3,isqrt(t)+1,2)):
            raise ValueError('multipliers must be positive odd squarefree integers')
        common=gcd(t,n)
        if 1<common<n:
            return dict(out,factors=sorted((common,n//common)),method='multiplier gcd')
        if common==n:
            continue
        start=perf_counter()
        cert,stats=search(t*n,bound,span,single_large=single_large)
        row=dict(multiplier=t,stats=asdict(stats),sieve_s=round(perf_counter()-start,4))
        out['trials'].append(row)
        if cert is None:
            row['outcome']='no unit'
            continue
        row['support']=len(cert.coefficients)
        start=perf_counter()
        hit=factor_from_multiple(n,cert.interval.lower,cert.interval.upper,multiplier=t)
        row['jump_s']=round(perf_counter()-start,4)
        if hit is None:
            row['outcome']='unit without productive center'
            continue
        f,g=hit.factors
        if not 1<f<=g<n or f*g!=n:
            raise ArithmeticError('the proposed factorization did not verify')
        row['outcome']='split'
        row['jump']=asdict(hit)
        if keep_certificate:
            row['unit_coefficients']=sorted(cert.coefficients.items())
            row['log_lower']=str(cert.interval.lower)
            row['log_upper']=str(cert.interval.upper)
        return dict(out,factors=[f,g],method='midpoint')
    return dict(out,factors=None,method='finite search exhausted')


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('number',help='odd semiprime or path to its decimal representation')
    ap.add_argument('--bound',type=int,default=6500,help='small prime bound')
    ap.add_argument('--span',type=int,default=2_000_000,help='locations immediately above sqrt(t*n), per multiplier')
    ap.add_argument('--multipliers',default='1,3,5,7,11,15')
    ap.add_argument('--smooth-only',action='store_true')
    ap.add_argument('--certificate',action='store_true')
    args=ap.parse_args()
    n=int(args.number) if args.number.isdecimal() else int(Path(args.number).read_text().strip())
    result=split(n,args.bound,args.span,tuple(map(int,args.multipliers.split(','))),
                 single_large=not args.smooth_only,keep_certificate=args.certificate)
    print(dumps(result,indent=2))
