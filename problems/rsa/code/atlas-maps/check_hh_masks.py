"""Finite independent checks of normalized-mask theorems; no factoring run."""
from itertools import combinations
from math import gcd, prod
from pathlib import Path
from time import perf_counter
import json
import argparse
import platform
import resource
import sys


def primes_to(n):
    return [p for p in range(3,n+1,2) if all(p%d for d in range(2,int(p**0.5)+1))]


def character(c,p):
    if c%p==0:return 0
    return 1 if pow(c%p,(p-1)//2,p)==1 else -1


def crt_pair(a,m,b,n):
    return (a+m*((b-a)*pow(m,-1,n)%n))%(m*n)


def verify():
    start=perf_counter()
    summary=[]
    counts={'raw_masks':0,'centered_pair_correlations':0,'affine_template_checks':0,
            'raw_two_mask_unions':0,'realized_stationary_rows':0}
    raw_max_bytes=0
    for p in primes_to(97):
        square={i*i%p for i in range(p)}
        inv4=pow(4,-1,p)
        masks={}
        centered={}
        qr=[]
        nonqr={}
        full=(1<<p)-1
        nonresidue=next(c for c in range(1,p) if character(c,p)==-1)
        templates={1:[i for i in range(p) if (i*i-1)%p in square],
                   -1:[i for i in range(p) if (i*i-nonresidue)%p in square]}
        for c in range(1,p):
            chi=character(c,p)
            for t in range(p):
                values=[i for i in range(p) if ((i+t)**2-c)%p in square]
                mask=sum(1<<i for i in values)
                assert mask not in masks,(p,t,c,masks.get(mask))
                masks[mask]=(t,c)
                assert len(values)==(p+chi)//2
                assert sum(values)%p==(-t*len(values))%p
                if p>=5:
                    assert sum((i+t)**2 for i in values)%p==c*(1+2*chi)*inv4%p
                if p>=7:
                    assert sum((i+t)**4 for i in values)%p==c*c*(5+8*chi)*pow(16,-1,p)%p
                kappa=1 if chi==1 else nonresidue
                root=next(r for r in range(1,p) if r*r*kappa%p==c)
                transformed={(root*j-t)%p for j in templates[chi]}
                assert transformed==set(values)
                counts['affine_template_checks']+=1
                counts['raw_masks']+=1
                if t==0:centered[c]=mask
                if chi==1:qr.append((mask,t,c))
                else:nonqr[mask]=(t,c)
        assert len(masks)==p*(p-1)
        raw_max_bytes=max(raw_max_bytes,sys.getsizeof(masks)+sum(sys.getsizeof(x)+sys.getsizeof(y) for x,y in masks.items()))
        # Every coordinate is accepted by exactly half of the centered classes.
        for i in range(p):
            assert sum((m>>i)&1 for m in centered.values())==(p-1)//2
        # Exact correlations across c for distinct squared coordinates.
        squares=sorted(square)
        for a,b in combinations(squares,2):
            observed=sum(int((a-c)%p in square and (b-c)%p in square) for c in range(1,p))
            expected=(p-3+(1+character(-1,p))*character(b-a,p))//4
            assert observed==expected,(p,a,b,observed,expected)
            counts['centered_pair_correlations']+=1
        # Complement masks: QR/QNR unions cover exactly by complementation.
        mixed_cover=0
        for mask,t,c in qr:
            target=full^mask
            if target in nonqr:
                u,d=nonqr[target]
                assert t==u and (p==3 and c==1 and d==2 or p in (5,7) and d==3*c%p)
                mixed_cover+=1
        assert mixed_cover== (p*(p-1)//2 if p in (3,5,7) else 0)
        # All QR/QR full unions. The formulas prove all larger-prime cases too.
        qr_cover=0
        for j,(mask,t,c) in enumerate(qr):
            for other,u,d in qr[j+1:]:
                if mask|other!=full:continue
                qr_cover+=1
                intersection=mask&other
                assert intersection.bit_count()==1
                z=intersection.bit_length()-1
                a=(-t-z)%p
                b=(-u-z)%p
                if p==3:
                    assert c==d==1 and t!=u
                else:
                    assert (a+b)%p==0
                    if p==5:
                        assert (a==0 and (c+d)%p==0) or (a!=0 and c==d==a*a%p)
                    elif p in (7,11):
                        assert a!=0 and c==d==(-2*a*a*pow(3,-1,p))%p
                    elif p==13:
                        assert a==b==0 and (c+d)%p==0
                    else:
                        raise AssertionError(('unexpected full union',p,t,c,u,d))
        expected_qr={3:3,5:15,7:21,11:55,13:39}.get(p,0)
        assert qr_cover==expected_qr,(p,qr_cover,expected_qr)
        counts['raw_two_mask_unions']+=qr_cover+mixed_cover
        # Minimal centered cover size for this finite p, searching up to 4.
        first_cover=None
        for k in range(1,5):
            for cs in combinations(centered,k):
                union=0
                for c in cs:union|=centered[c]
                if union==full:
                    first_cover=list(cs)
                    break
            if first_cover:break
        assert first_cover
        summary.append({'prime':p,'distinct_raw_masks':len(masks),
                        'raw_full_union_pairs':qr_cover+mixed_cover,
                        'minimal_centered_cover_size_checked':len(first_cover),
                        'centered_cover_example':first_cover})
    # CRT full-family incidence and stationary row realization without factors.
    stationary=[]
    for N,m,L in [(47897,15,11),(47897,9,35)]:
        assert gcd(m,L)==gcd(N,m*L)==1 and m*m>=L and m%2
        units=[c for c in range(1,L) if gcd(c,L)==1]
        for t in range(L):
            tau=m*m*t%L
            b0=tau*pow(2,-1,m)%m
            a0=pow(N,-1,m*m)*(tau-b0)%(m*m)
            for c in units:
                a=crt_pair(a0,m*m,1,L)
                b=crt_pair(b0,m*m,c*pow(m,4,L)*pow(4*N,-1,L)%L,L)
                assert 0<a<m*m*L and 0<b<m*m*L
                assert (a*N-b)%m==0
                actual_tau=(a*N+b)%(m*m)
                assert actual_tau==tau
                assert actual_tau*pow(m*m,-1,L)%L==t
                assert 4*a*b*N*pow(m**4,-1,L)%L==c
                counts['realized_stationary_rows']+=1
        primes=[p for p in primes_to(L) if L%p==0]
        assert prod(primes)==L
        incidence=0
        for c in units:
            incidence+=sum(all(character(i*i-c,p)>=0 for p in primes) for i in range(L))
        assert incidence==L*len(units)//2**len(primes)
        stationary.append({'N':N,'m':m,'L':L,'classes':L*len(units),
                           'centered_incidence':incidence,'factor_knowledge_used':False})
    elapsed=perf_counter()-start
    cpu=next((line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')),None)
    return {'status':'all assertions passed','scope':'finite normalized-mask verification, not a factoring benchmark',
            'counts':counts,'elapsed_seconds':elapsed,'hardware':{'cpu':cpu,'python':sys.version,'platform':platform.platform(),'single_process':True},
            'storage':{'persistent_mask_index_bytes':0,'largest_raw_dictionary_shallow_bytes':raw_max_bytes,
                       'peak_process_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss},
            'cost_record':{'T_build':0,'T_setup':0,'T_online':0,'T_verify_seconds':elapsed,
                           'S_index_bytes':0,'S_peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                           'note':'all temporary construction and enumeration charged to verification'},
            'prime_results':summary,'stationary_realization':stationary}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=verify()
    encoded=json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_text(encoded)
    else:
        print(encoded,end='')
