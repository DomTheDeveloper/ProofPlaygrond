"""Independent integer verifiers for the supplied 2,048-bit case and its controls."""

import csv
import gzip
import json
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd, isqrt
from pathlib import Path
from time import perf_counter

HERE = Path(__file__).resolve().parent
CASES = json.loads((HERE.parent/'interval-study'/'cases.json').read_text())
N = int(CASES['21']['N'])
B = 1 << 1024
BLOCK = 65536
MODS = (128, 81, 49, 25, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
        53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113)


def rounded_fraction(x):
    return (2*x.numerator+x.denominator)//(2*x.denominator)


def verify_centers():
    # Direct powers of the common-ratio bracket, in a different fixed-point scale.
    # The interval is independently narrowed by iterating the square root of scaled N.
    scale = 1 << 1217
    def ceil(x,y): return -(-x//y)
    low = B*B*scale//N
    high = ceil(B*B*scale,N)
    for _ in range(12):
        low = isqrt(low*scale)
        high = 1+isqrt(high*scale-1)
    bounds = [(N*scale//B,ceil(N*scale,B))]
    for _ in range(2048):
        a,b=bounds[-1]
        bounds.append((a*low//scale,ceil(b*high,scale)))
    def harmonic(a,b): return rounded_fraction(Fraction(2*a*b,scale*(a+b)))
    # Round sqrt(x)/scale by comparing against the exact half-integer boundary.
    def geometric(a,b):
        v=isqrt(a*b)//scale
        return v+int(4*a*b >= (scale*(2*v+1))**2)
    centers={}
    for i,((l,u),(ll,uu)) in enumerate(zip(bounds,bounds[1:]),1):
        for name,f in [('grid-harmonic',harmonic),('grid-geometric',geometric)]:
            v=f(l,ll); assert v==f(u,uu)
            centers[(name,i)]=v
    whole_low=bounds[0][0]; whole_high=bounds[0][1]
    root=isqrt(N*scale**2)
    centers['whole-harmonic',0]=harmonic(whole_low,root)
    assert harmonic(whole_high,root+1)==centers['whole-harmonic',0]
    centers['midpoint-floor',0]=isqrt(isqrt(N**3//B**2))
    def harmonic_band(n):
        r=isqrt(n*scale**2)
        return Fraction(2*n*scale,B*scale+r+1), Fraction(2*n*scale,B*scale+r)
    h_low,h_high=harmonic_band(N)
    for key in ('19','20'):
        nc,pc,qc=(int(CASES[key][k]) for k in ('N','p','q'))
        assert pc*qc==nc
        lc,uc=harmonic_band(nc)
        v=rounded_fraction(pc*h_low/uc)
        assert v==rounded_fraction(pc*h_high/lc)
        centers['transfer-'+key,0]=v
    return centers


@lru_cache(maxsize=None)
def divisor_mask(m,c):
    # If a prime power m is coprime to N and gcd(a,b)=1, at least one of
    # a*p and b*q is a unit. The sum is v+c/v mod m, where c=a*b*N.
    sums={(v+c*pow(v,-1,m))%m for v in range(m) if gcd(v,m)==1}
    if len(sums)==m: return None
    base=sum(1<<i for i in sums)
    copies=(BLOCK+2*m-1)//m
    return base*((1<<(copies*m))-1)//((1<<m)-1)


def independently_check_interval(n,lo,hi,a,b):
    assert 1<lo<=hi<n and a>0 and b>0 and gcd(a,b)==1
    value=a*b*n
    lval=Fraction(a*lo*lo+b*n,lo); rval=Fraction(a*hi*hi+b*n,hi)
    if a*lo*lo<=b*n<=a*hi*hi:
        first=isqrt(4*value-1)+1
    else:
        smallest=min(lval,rval);first=-(-smallest.numerator//smallest.denominator)
    largest=max(lval,rval);last=largest.numerator//largest.denominator
    masks=[(m,x) for m in MODS if (x:=divisor_mask(m,value%m)) is not None]
    results=set(); exact=0
    for s0 in range(first,last+1,BLOCK):
        length=min(last+1-s0,BLOCK)
        viable=(1<<length)-1
        for m,pattern in masks:
            viable &= pattern >> (s0%m)
            if not viable: break
        while viable:
            bit=viable&-viable; viable-=bit
            height=s0+bit.bit_length()-1
            d=height*height-4*value
            if d<0: continue
            exact+=1
            root=isqrt(d)
            if root*root!=d: continue
            for z in (height-root,height+root):
                p,r=divmod(z,2*a)
                if r==0 and lo<=p<=hi and n%p==0: results.add(p)
    return first,last,results,exact


def audit_grid(centers):
    meta=json.loads((HERE/'grid-results.json').read_text())
    radius=1<<meta['radius_bits']
    all_centers=sorted(centers.values())
    assert all(a+radius<b-radius for a,b in zip(all_centers,all_centers[1:]))
    assert all_centers[0]-radius>=(N+B-2)//(B-1) and all_centers[-1]+radius<=isqrt(N)
    seen=set(); total=direct=0
    assert all(gcd(N,m)==1 for m in MODS)
    with gzip.open(HERE/'grid-certificates.csv.gz','rt',newline='') as inp:
        for row in csv.DictReader(inp):
            key=row['kind'],int(row['index'])
            assert key not in seen
            seen.add(key);p=centers[key]
            assert p==int(row['center'])
            a,b=int(row['a']),int(row['b'])
            first,last,found,count=independently_check_interval(N,p-radius,p+radius,a,b)
            assert not found and row['divisors']==''
            assert first==int(row['min_s']) and last==int(row['max_s'])
            first += (a+b-first)%2
            num=max(0,(last-first)//2+1)
            assert num==int(row['parity_heights'])
            total+=num;direct+=count
    assert seen==centers.keys() and total==sum(v['heights'] for v in meta['groups'].values())
    return {'distinct_centers':len(seen),'radius_bits':meta['radius_bits'],
            'parity_heights':total,'independent_integer_roots_checked':direct}


def certify_polynomials(centers):
    reports={}
    for f in sorted(HERE.glob('*-degree-*.json')):
        d=json.loads(f.read_text());center=int(d['center']);m=d['power'];coeff=list(map(int,d['coefficients']))
        kind=d.get('estimate','midpoint-floor');assert centers[kind,0]==center
        ell=d['no_root_modulus']
        assert ell>1
        residues={sum(v*pow(x,i,ell) for i,v in enumerate(coeff))%ell for x in range(ell)}
        assert 0 not in residues
        for j in range(m):
            shifted=sum(comb(i,j)*coeff[i]*(-center)**(i-j) for i in range(j,len(coeff)))
            assert shifted%N**(m-j)==0
        def valid(r):
            return 0<=r<center and sum(abs(v)*r**i for i,v in enumerate(coeff))<(center-r)**m
        lo=int(d['radius']);assert valid(lo)
        hi=lo*2
        while valid(hi): lo,hi=hi,hi*2
        while hi-lo>1:
            mid=(lo+hi)//2
            if valid(mid):lo=mid
            else:hi=mid
        assert valid(lo) and not valid(hi)
        reports[f.name]={'estimate':kind,'degree':len(coeff)-1,'radius':str(lo),
                         'radius_power_of_two':lo.bit_length()-1,'nonzero_modulus':ell}
    return reports


def positive_controls():
    # Use the supplied factors exclusively to place and score the control intervals.
    from grid import choose_slope,check_heights
    radius=1<<358
    count=0
    for key in ('19','20'):
        n,p=(int(CASES[key][k]) for k in ('N','p'))
        for center in (p-radius,p+radius):
            a,b,first,last=choose_slope(n,center,radius)
            lo,hi=center-radius,center+radius
            assert check_heights(n,a,b,first,last,lo,hi)[2]==[p]
            assert independently_check_interval(n,lo,hi,a,b)[2]=={p}
            count+=1
    return count


if __name__=='__main__':
    start=perf_counter()
    centers=verify_centers()
    result={'grid':audit_grid(centers),'polynomials':certify_polynomials(centers),
            'known_factor_endpoint_controls':positive_controls(),'seconds':perf_counter()-start}
    (HERE/'checked.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['grid'],result['known_factor_endpoint_controls'],list(result['polynomials']),flush=True)
