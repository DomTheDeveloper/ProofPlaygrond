"""Exhaustive finite validation of signed local groups and complete N-only recoveries."""
import argparse
from collections import Counter
from itertools import combinations
import json
from math import gcd,isqrt
from pathlib import Path
from random import Random
from time import perf_counter

from signed_projection import jacobi, recover


def mul(r,d,a,b):
    x,y=a; z,w=b
    return (x*z+d*y*w)%r,(x*w+y*z)%r


def power(r,d,a,e):
    v=(1,0)
    while e:
        if e%2: v=mul(r,d,v,a)
        a=mul(r,d,a,a);e//=2
    return v


def legendre(r,d):
    x=pow(d%r,(r-1)//2,r)
    return -1 if x==r-1 else x


def local(r,d):
    group={(a,b) for a in range(r) for b in range(r) if (a*a-d*b*b)%r==1}
    assert len(group)==r-legendre(r,d)
    images=Counter()
    for x in range(r):
        for y in range(r):
            v=(x*x-d*y*y)%r
            if v:
                inv=pow(v,-1,r)
                images[((x*x+d*y*y)*inv%r,2*x*y*inv%r)]+=1
    assert set(images)==group and all(k==r-1 for k in images.values())
    return group


def local_census():
    checked_quads=local_seeds=orders=0
    for p,q in combinations([3,5,7,11,13,17,19],2):
        n=p*q
        seen=set()
        for d in range(1,n):
            if gcd(d,n)>1:continue
            ep,eq=legendre(p,d),legendre(q,d)
            if (ep,eq) in seen:continue
            seen.add((ep,eq));checked_quads+=1
            gp,gq=local(p,d),local(q,d)
            j=jacobi(d,n)
            assert j==ep*eq
            m,v=len(gp),len(gq);g=gcd(m,v)
            assert gcd(n-j,m)==g==gcd(n-j,v)
            assert gcd(m//g,v//g)==1
            assert (m==v)==(q-p==2 and ep==-1 and eq==1)
            lists=[]
            for r,group in [(p,gp),(q,gq)]:
                image={power(r,d,t,n-j) for t in group}
                assert len(image)==len(group)//g
                rorders=[]
                for t in image:
                    tord=next(k for k in range(1,len(image)+1) if power(r,d,t,k)==(1,0))
                    assert len(image)%tord==0
                    rorders.append(tord)
                lists.append(rorders)
            local_seeds+=m*v
            for a in lists[0]:
                for b in lists[1]:
                    assert a==b==1 or a!=b
                    assert min(a,b)<=min(m,v)//g
                    orders+=1
        assert len(seen)==4
    return dict(quadrants=checked_quads,crt_torus_elements=local_seeds,projected_order_pairs=orders)


def check_record(n,out,labels):
    assert out['status']=='factored' and out['factors']==labels
    p,q=labels;assert n==p*q
    source=out['source']
    if source=='twin':
        assert isqrt(n+1)**2==n+1
    elif source=='discriminant_gcd':
        assert gcd(n,out['D']) in labels
    elif source=='norm_gcd':
        x,y=out['seed_xy']
        assert out['norm']==(x*x-out['D']*y*y)%n and gcd(n,out['norm']) in labels
    else:
        d=out['D']; x,y=out['seed_xy']
        denom=pow((x*x-d*y*y)%n,-1,n)
        orig=((x*x+d*y*y)*denom%n,2*x*y*denom%n)
        assert tuple(out['original_point'])==orig
        b=power(n,d,orig,n-jacobi(d,n))
        assert b==tuple(out['projected_point']) and b!=(1,0)
        rows=[power(n,d,b,e) for e in out['exponents']]
        assert rows==list(map(tuple,out['points']))
        i=out['coordinate']
        residue=(rows[0][i]-rows[1][i])%n
        assert residue==out['residue'] and gcd(n,residue) in labels
        if source=='torus_vector':
            assert gcd(n,*(x-y for x,y in zip(*rows))) in labels
        else:assert source=='torus_coordinate'


def solver_census():
    primes=[p for p in range(3,102,2) if all(p%i for i in range(2,isqrt(p)+1))]
    sources=Counter();quadrants=Counter(); fixed=adaptive=0
    for p,q in combinations(primes,2):
        n=p*q;seed=269129+n
        for d in (-7,-5,-3,-2,-1,1,2,3,5,7):
            out=recover(n,D=d,rng=Random(seed+d))
            fixed+=1
            check_record(n,out,[p,q]);sources[out['source']]+=1
            if 'J' in out:
                signs=legendre(p,d),legendre(q,d)
                quadrants[str(signs)]+=1
        out=recover(n,rng=Random(seed),shots=4)
        check_record(n,out,[p,q]);adaptive+=1;sources[out['source']]+=1
    return dict(distinct_pairs=len(primes)*(len(primes)-1)//2,p_max=max(primes),fixed_D=fixed,
                random_D=adaptive,sources=dict(sources),fixed_sampled_quadrants=dict(quadrants))


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--output',type=Path,default=Path(__file__).with_name('signed_checks.json'))
    a=cli.parse_args();t=perf_counter()
    data=dict(local=local_census(),solver=solver_census(),seed_rule='269129+N+D or 269129+N')
    data['seconds']=perf_counter()-t
    a.output.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data))
