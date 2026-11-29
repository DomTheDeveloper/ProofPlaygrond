"""End-to-end certified evaluation from a promised squarefree N = 3 mod 4."""
import argparse
from dataclasses import asdict, dataclass
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter
from sympy import isprime
from class_orders import refine_candidates
from class_regulator import decimal_endpoint
from fast_eval import kronecker
from giant_regulator import giant_regulator
from midpoint import factor_from_multiple
from midpoint_split import split
from prime_enclosure import enclose_L
from unit_index import unit_index_regulator


def binary_rank(rows):
    basis={}
    for row in rows:
        while row:
            first=row.bit_length()-1
            if first not in basis:
                basis[first]=row
                break
            row^=basis[first]
    return len(basis)


def class_progression(n,regulator):
    """Find a proved arithmetic progression for the ordinary class number."""
    hit=factor_from_multiple(n,*regulator)
    factors=None if hit is None else tuple(sorted(hit.factors))
    if factors is not None:
        p,q=factors
        if not (1<p<=q<n and p*q==n):
            raise ArithmeticError('midpoint split is inconsistent')
        # SymPy's primality test is deterministic below 2^64.
        if p!=q and q<(1<<64) and isprime(p) and isprime(q):
            p,q=(p,q) if p%4==3 else (q,p)
            if p%4!=3 or q%4!=1:
                raise ArithmeticError('wrong prime discriminants')
            signed=(-4,-p,q)
            rows=[]
            for j,ell in enumerate((2,p,q)):
                mask=0
                for i,d in enumerate(signed):
                    if i!=j and kronecker(d,ell)==-1:
                        mask|=1<<i
                mask|=(mask.bit_count()%2)<<j
                rows.append(mask)
            rank4=2-binary_rank(rows)
            if rank4<0:
                raise ArithmeticError('invalid Redei matrix')
            if rank4==0:
                return (4,2),factors
            return (1<<(1+rank4),0),factors
        return (2,0),factors
    # A squarefree odd composite with this discriminant has even ordinary h.
    for a in (2,3,5,7,11,13):
        if 1<a<n and (gcd(a,n)>1 or pow(a,n-1,n)!=1):
            return (2,0),None
    return (1,0),None


def integer_candidates(n, reg, l_bounds, progression):
    rlo,rhi=reg
    llo,lhi=l_bounds
    root=isqrt(n)
    min_h=max(1,-(-(llo*root)//rhi)) if llo>0 else 1
    max_h=lhi*(root+1)//rlo
    modulus,residue=progression
    start=min_h+(residue-min_h)%modulus
    return range(start,max_h+1,modulus)


def isolate_h(n,reg,digits=70,*,max_blog=None,xlog=None,bins=256):
    progression,factors=class_progression(n,reg)
    natural_k=max(12,((4*n).bit_length()+1)//2+4)
    if xlog is None and natural_k>64:
        return dict(h=None,progression=list(progression),factors=factors,
                    reason='The conductor exceeds the supported scale of the native prime grid.')
    k=min(59,natural_k) if xlog is None else xlog
    first=max(9,(k+1)//2,k-29)
    last=min(first+5,k-1,30) if max_blog is None else min(max_blog,k-1,30)
    if first>last or k>59:
        raise ValueError('conductor exceeds this prime-grid implementation or chosen prime budget')
    prior=None
    attempts=[]
    tried_orders=False
    trials=[]
    for b in range(first,last+1):
        density=min(1024,2*bins) if prior is not None and b==last else bins
        enclosure=enclose_L(n,b,k,density)
        prior=(enclosure.lo,enclosure.hi) if prior is None else (max(prior[0],enclosure.lo),min(prior[1],enclosure.hi))
        if prior[0]>prior[1]:
            raise ArithmeticError('inconsistent L-function enclosures')
        possible=integer_candidates(n,reg,prior,progression)
        count=max(0,(possible.stop-possible.start+possible.step-1)//possible.step)
        attempts.append(dict(log2_B=b,log2_X=k,bins=density,prime_count=enclosure.primes,
                             smooth=str(enclosure.smooth),grid_error=str(enclosure.grid_error),
                             arithmetic_error=str(enclosure.arithmetic_error),unknown_primes=str(enclosure.unknown_primes),
                             dirichlet_tail=str(enclosure.dirichlet_tail),L_lower=str(prior[0]),L_upper=str(prior[1]),
                             candidate_count=count))
        if count==0:
            raise ArithmeticError('no admissible class number in the enclosure')
        # An ideal-order obstruction can eliminate many class numbers in a single test.
        # Retain every proved restriction if a later grid is needed.
        if trials:
            for trial in trials:
                if not trial['principal']:
                    divisor=trial['proposed_divisor']
                    possible=[h for h in possible if h%divisor==0]
            count=len(possible)
            if count==0:
                raise ArithmeticError('the analytic and algebraic certificates conflict')
        if not tried_orders and 1 < count <= 512 and (count>=12 or b==last):
            estimate=enclosure.smooth*isqrt(n)/reg[0]
            possible,trials=refine_candidates(n,reg,possible,estimate)
            tried_orders=True
            count=len(possible)
        if count==1:
            h=possible[0]
            if h*(reg[1]-reg[0])>=Fraction(1,10**digits):
                raise ArithmeticError('regulator precision is insufficient for the requested product precision')
            return dict(h=h,T=[str(h*x) for x in reg],progression=list(progression),factors=factors,
                        attempts=attempts,ideal_tests=trials)
    out=dict(h=None,candidate_count=count,progression=list(progression),factors=factors,
             attempts=attempts,ideal_tests=trials)
    if count<=512:
        out['candidates']=list(possible)
    else:
        out.update(candidate_start=possible.start,candidate_step=possible.step)
    return out


def evaluate(n,digits=70,*,babies=None,giants=None,method='auto',bound=18000,span=4_000_000,
             max_prime_index=25000,max_blog=None,xlog=None,bins=256,twists=False):
    if n<3 or n%4!=3 or digits<1:
        raise ValueError('expected a squarefree positive radicand congruent to 3 mod 4 and a positive digit count')
    selected=('giants' if n.bit_length()<=84 else 'relations') if method=='auto' else method
    if selected not in ('giants','relations'):
        raise ValueError('unknown regulator method')
    babies=(600_000 if selected=='giants' else 650_000) if babies is None else babies
    giants=(2_200_000 if selected=='giants' else 150_000) if giants is None else giants
    start=perf_counter()
    if selected=='giants':
        r=giant_regulator(n,babies,giants,digits+8)
    else:
        r=unit_index_regulator(n,bound=bound,span=span,babies=babies,giants=giants,
                               digits=digits+8,max_prime_index=max_prime_index)
    stats=asdict(r)
    reg=stats.pop('regulator')
    out=dict(n=n,method=selected,regulator_stats=stats,regulator_seconds=perf_counter()-start)
    if reg is None:
        out['R']=None
        return out
    out['R']=list(map(str,reg))
    out.update(isolate_h(n,reg,digits,max_blog=max_blog,xlog=xlog,bins=bins))
    if out.get('factors'):
        out['factor_source']='original midpoint'
    elif twists:
        extra=split(n,multipliers=(3,5,7,11,15))
        out['twist_trials']=extra['trials']
        if extra['factors']:
            out.update(factors=extra['factors'],factor_source='multiplied-radicand midpoint')
    out['total_seconds']=perf_counter()-start
    return out


def main():
    import json
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('number')
    ap.add_argument('--digits',type=int,default=70)
    ap.add_argument('--method',choices=('auto','giants','relations'),default='auto')
    for name in ('babies','giants','max-blog','xlog'):
        ap.add_argument('--'+name,type=int)
    ap.add_argument('--bound',type=int,default=18000)
    ap.add_argument('--span',type=int,default=4_000_000)
    ap.add_argument('--max-prime-index',type=int,default=25000)
    ap.add_argument('--bins',type=int,default=256)
    ap.add_argument('--twists',action='store_true',help='try multiplied radicands if the original midpoint gives no factor')
    ap.add_argument('--json',action='store_true')
    args=vars(ap.parse_args())
    arg=args.pop('number'); machine=args.pop('json')
    n=int(arg) if arg.isdecimal() else int(Path(arg).read_text())
    try:
        out=evaluate(n,**args)
    except ValueError as exc:
        ap.exit(2,f'{exc}\n')
    if machine:
        print(json.dumps(out,indent=2))
        return
    if out.get('h') is None:
        print('regulator search:',out['regulator_stats'])
        print('remaining class-number candidates:',out.get('candidate_count','undetermined'))
    else:
        print('h =',out['h'])
    for variable in ('R','T'):
        if out.get(variable):
            lo,hi=map(Fraction,out[variable])
            print(variable,'in',decimal_endpoint(lo,args['digits'],False),decimal_endpoint(hi,args['digits'],True))
    if out.get('factors'):
        print('midpoint factorization:',*out['factors'])
    print('seconds:',round(out.get('total_seconds',out['regulator_seconds']),3))


if __name__=='__main__':
    main()
