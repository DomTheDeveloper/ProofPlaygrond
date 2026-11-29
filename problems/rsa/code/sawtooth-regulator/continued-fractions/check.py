"""Small exhaustive checks and independent validation of public factor and direction receipts."""
from fractions import Fraction
from itertools import product
from math import gcd,isqrt
from pathlib import Path
import json

from pencils import offsets,reduced_square

HERE=Path(__file__).resolve().parent


def check_pencils():
    tested=hits=zero_branch=0
    # All signed unimodular bases in this box, including negative leading coefficient.
    for v in product(range(-3,4),repeat=4):
        b0,a0,b1,a1=v
        if abs(b0*a1-a0*b1)!=1: continue
        for d in [3,5,6,7,10,13,15,21,29,34,67,101]:
            A=b0*b0-d*a0*a0
            B=b0*b1-d*a0*a1
            C=b1*b1-d*a1*a1
            assert B*B-A*C==d and C
            possible=offsets(d,B,C)
            assert len(set(possible))==len(possible)<=7
            answer={k for k in possible if 2*(B+C*k)%(A+2*B*k+C*k*k)==0}
            # Outside this independent range, the quadratic strictly dominates the linear test.
            lim=(abs(B)+isqrt(d+C*C)+1)//abs(C)+5
            expected=set()
            for k in range(-lim,lim+1):
                b,a=b0+k*b1,a0+k*a1
                e=b*b-d*a*a
                if (2*b)%e==0:
                    x=Fraction(b*b+d*a*a,e); y=Fraction(2*a*b,e)
                    assert x.denominator==y.denominator==1 and x*x-d*y*y==1
                    expected.add(k)
            assert answer==expected
            zero_branch+=sum(B+C*k==0 for k in answer)
            tested+=1
            hits+=len(answer)
    return dict(pencils=tested,integral_offsets=hits,zero_cross_term_offsets=zero_branch)


def check_cayley():
    total=0
    for n,d,power in [(15,15,1),(15,15,2),(21,21,1),(33,33,1),(35,105,1)]:
        mod=n**power
        plus=set()
        for t in range(mod):
            inv=pow(1-d*t*t,-1,mod)
            x=(1+d*t*t)*inv%mod
            y=2*t*inv%mod
            assert (x*x-d*y*y-1)%mod==0 and y*pow(x+1,-1,mod)%mod==t
            plus.add((x,y))
        brute={(x,y) for x in range(mod) for y in range(mod) if (x*x-d*y*y-1)%mod==0}
        assert len(brute)==4*mod and plus=={(x,y) for x,y in brute if x%n==1}
        assert all(1<gcd(x+1,n)<n for x,y in brute if x%n not in (1,n-1))
        total+=len(brute)
    return total


def check_density():
    X=1<<1023
    H=1<<512
    # 0.69 < log(2) < 0.7; Rosser--Schoenfeld Corollary 1.
    prime_lower=Fraction(2,717)-Fraction(1883,1000*705)
    assert prime_lower>Fraction(1,10000)
    numerator=4*H*(H+1)+8*X*360
    denominator=Fraction(X*X,3*10000**2)
    assert numerator*(1<<983)<denominator
    M=10**6
    # Sum over delta|m. Sum sqrt(m)/delta <= 2M sqrt(M) and
    # sum tau(m)/sqrt(m) <= 2 sqrt(M)(1+log M) < 30 sqrt(M).
    combined=8*(2*M*1000*(H*(H+1)//2)+2*X*1000*15*360)
    assert combined*(1<<960)<denominator
    return dict(maximum_a='2^512',m1_strict_probability_upper_bound='2^-983',
                maximum_multiplier=M,all_odd_squarefree_twists_strict_upper_bound='2^-960')


def check_receipts():
    scored=json.loads((HERE/'scoring.json').read_text())
    successes=0
    for item in scored:
        r=json.loads((HERE/(item['label']+'.json')).read_text())
        n,p,q=map(int,(item['n'],item['p'],item['q']))
        assert p*q==n and n.bit_length()==2048 and p.bit_length()==q.bit_length()==1024
        if 'a' not in item:
            assert r['answer'] is None
            continue
        a,v=int(item['a']),int(item['b'])
        assert gcd(a,v)==1 and p*v*v-q*a*a==item['s']
        cert=r['attempts'][0]['factor']
        assert cert['k']==0 and int(cert['gcd'])==p
        x,y=int(cert['unit']['x']),int(cert['unit']['y'])
        assert x*x-n*y*y==1 and gcd(x+1,n)==p
        # Compute the actual CF convergent via the rational interval encoding,
        # independently of the search's local pencil coefficients.
        num,den=p*v,a
        floor=isqrt(n)
        P,Q=0,1
        hm,h,vm,w=0,1,1,0
        for _ in range(cert['index']+1):
            z=(floor+P)//Q
            hm,h=h,z*h+hm
            vm,w=w,z*w+vm
            P=z*Q-P
            assert (n-P*P)%Q==0
            Q=(n-P*P)//Q
        assert (h,w)==(num,den)
        lo,hi=floor+1,(1<<1024)-1
        for bit in r['answer']['balanced_direction_bits']:
            mid=(lo+hi)//2
            if bit=='0': hi=mid
            else: lo=mid+1
            assert lo<=q<=hi
        assert lo==hi==q
        successes+=1
    return dict(structured_factors=successes,products_checked=len(scored))


def check_ramified_witnesses():
    from itertools import combinations
    primes=[u for u in range(3,200,2) if all(u%k for k in range(2,isqrt(u)+1))]
    fields=witnesses=borderline=0
    for p,q in combinations(primes,2):
        for m in (1,3,5,7,15):
            if gcd(m,p*q)!=1:
                continue
            d=p*q*m
            P,Q=0,1
            hm,h,km,k=0,1,1,0
            convergents=set()
            while True:
                z=(isqrt(d)+P)//Q
                hm,h=h,z*h+hm
                km,k=k,z*k+km
                if k>40: break
                convergents.add((h,k))
                P=z*Q-P
                Q=(d-P*P)//Q
            fields+=1
            for part in range(1,m+1):
                if m%part:continue
                for t in (p,q):
                    g=part*t
                    other=d//g
                    if g>=other:continue
                    for a in range(1,41):
                        for s in (-2,-1,1,2):
                            v2,r=divmod(other*a*a+s,g)
                            v=isqrt(v2)
                            if r or v==0 or v*v!=v2 or gcd(g*v,a)!=1:continue
                            assert (g*v,a) in convergents
                            assert gcd(g*v,p*q) in (p,q)
                            witnesses+=1
                            borderline+=int(abs(s)==2)
    return dict(fields=fields,witnesses=witnesses,absolute_sign_two=borderline)


if __name__=='__main__':
    print(json.dumps(dict(pencils=check_pencils(),local_solutions=check_cayley(),
                          small_semiprimes=check_ramified_witnesses(),
                          density=check_density(),public=check_receipts()),indent=2))
