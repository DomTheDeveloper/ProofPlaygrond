"""Signed prime-power rank distributions. Terms are (exponent,residue)->weight.
All source sets are complete low-digit cylinders inside a complete p^k period.
The coefficients a of p^v a*x^m*(1+pR(x)) are units; m is a unit mod p.
"""
from collections import defaultdict
from math import gcd
from time import perf_counter
import random,json
from pathlib import Path
from verify import ap,poly

def classes(p,k,v,m,h,r,a,c,R):
    assert 0<=v<=k and 0<=h<=k and m>0 and m%p and a%p
    D=p**k; r%=p**h; out=defaultdict(int)
    def add(j,z,w):out[j,z%p**j]+=w
    if r:
        z=r;t=0
        while z%p==0:z//=p;t+=1
        j=min(k,h+v+(m-1)*t);mod=p**j
        add(j,c+a*p**v*pow(r,m,mod)*(1+p*poly(R,r)),p**(j-h))
    else:
        ceil=(k-v+m-1)//m
        add(k,c,p**(k-max(h,ceil)))
        roots={pow(u,m,p) for u in range(1,p)};g=gcd(m,p-1)
        for t in range(h,(k-v-1)//m+1):
            j=v+m*t+1
            for u in roots:add(j,c+a*p**(j-1)*u,g*p**(v+(m-1)*t))
    return dict(out)

def compress(p,k,terms):
    """Exact sparse signed distribution reduction using sibling collapse.
    If every child has nonzero weight of the same sign, extract the common
    signed weight of smallest magnitude into the parent. No missing children
    are created.
    No expansion of a residue class into individual residues occurs.
    """
    d={key:w for key,w in terms.items() if w};levels=defaultdict(set)
    for j,r in d:levels[j].add(r)
    steps=0
    for j in range(k,0,-1):
        if not levels[j]:continue
        M=p**(j-1);parents={r%M for r in levels[j]}
        for a in parents:
            children=[(j,a+i*M) for i in range(p)]
            weights=[d.get(c,0) for c in children]
            w=min(weights) if min(weights)>0 else max(weights) if max(weights)<0 else 0
            if w:
                key=(j-1,a);d[key]=d.get(key,0)+w;levels[j-1].add(a)
                for c in children:
                    z=d.get(c,0)-w
                    if z:d[c]=z
                    else:d.pop(c,None)
                steps+=1
    return {key:w for key,w in d.items() if w},steps

def merge_signed(p,k,P,Q):
    d=defaultdict(int,P)
    for key,w in Q.items():d[key]-=w
    raw=sum(w!=0 for w in d.values());d,steps=compress(p,k,d)
    return d,raw,steps

def count(p,terms,A,B):return sum(w*ap(A,B,r,p**j) for (j,r),w in terms.items())

def run():
    rng=random.Random(270272);start=perf_counter();tests=0;before=after=0;fully=0
    for _ in range(1800):
        p=rng.choice([2,3,5,7]);k=rng.randrange(1,6);D=p**k;h=rng.randrange(k+1);r=rng.randrange(p**h)
        args=[]
        for j in range(2):
            v=rng.randrange(k+1);m=rng.randrange(1,13)
            while m%p==0:m+=1
            a=rng.randrange(-20,21)
            while a%p==0:a+=1
            c=rng.randrange(-25,26);R=[rng.randrange(-8,9) for _ in range(3)]
            args.append((v,m,h,r,a,c,R))
        P,Q=[classes(p,k,*arg) for arg in args]
        S,raw,steps=merge_signed(p,k,P,Q);A=rng.randrange(-D,D+1);B=A+rng.randrange(0,2*D+1)
        direct=[]
        for v,m,h,r,a,c,R in args:
            direct.append(sum(ap(A,B,(c+p**v*a*x**m*(1+p*poly(R,x)))%D,D) for x in range(r,D,p**h)))
        assert count(p,S,A,B)==direct[0]-direct[1],(args,S,direct)
        # Independent target pointwise check (including the compressed class algebra)
        for y in range(min(D,12)):
            assert count(p,S,y,y)==count(p,P,y,y)-count(p,Q,y,y)
        tests+=1;before+=len(P)+len(Q);after+=len(S);fully+=not S
    # Different coefficient valuations and source cylinders can give identical
    # distributions after rescaling the comparison weight.
    # On odd inputs modulo 2^k, f(u)=u^odd*(1+2R(u)) is a permutation
    # of odds. 2*f(u) on the whole odd cylinder has multiplicity 2 at v2=1.
    # The normalized reference is the odd cylinder shifted into this output coset
    # by taking a source r=2 mod 4, linear P(x)=x and doubling its weight.
    p=2;k=2048;D=2**k;R=[13,-17,9,0,2];P=classes(p,k,1,295,1,1,3,0,R);Q=classes(p,k,0,1,2,2,1,0,[0]);Q={key:2*w for key,w in Q.items()}
    t=perf_counter();S,raw,steps=merge_signed(p,k,P,Q);dt=perf_counter()-t;assert S=={}
    # Stronger cancellation across unequal target exponents: uniform over a
    # parent and every child separately, signed merge finds exact equality.
    p=3;k=1000;P={(1,1):1};Q={(2,1+i*3):1 for i in range(3)}
    S,raw,steps=merge_signed(p,k,P,Q);assert not S and steps==1
    out={'signed_distribution_checks':tests,'total_input_terms':before,'total_output_terms':after,'identical_distributions':fully,'wall_s':perf_counter()-start,'different_valuation_benchmark':{'modulus_bits':2049,'polynomial_degree':299,'source_positions_log2':2047,'remaining_signed_classes':0,'merge_wall_s':dt},'unequal_depth_cancellation':True}
    (Path(__file__).parent/'signed_results.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':run()
