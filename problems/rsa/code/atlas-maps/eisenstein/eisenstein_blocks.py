"""Deterministic disk certificates for a²+ab+b²=N in the sector a>=b>0.

Eisenstein integers use (u,v) for u+v*w, with w²+w+1=0. Input factors
are never supplied to the solver. Python 3 and SymPy are required.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations
from math import comb, gcd, isqrt
from time import perf_counter

from sympy import Matrix, Poly, Rational, ZZ, ceiling, floor, symbols

Z = symbols("z")
ZERO = (0, 0)
ONE = (1, 0)
SPLIT_PRIMES = ((7, 2), (13, 3), (19, 7), (31, 5))


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def mul(x, y):
    u, v = x
    a, b = y
    return (u*a-v*b, u*b+v*a-v*b)


def conj(x):
    return (x[0]-x[1], -x[1])


def norm(x):
    u,v=x
    return u*u-u*v+v*v


def scale(k, x):
    return (k*x[0],k*x[1])


def powers(c, n):
    out=[ONE]
    for _ in range(n):
        out.append(mul(out[-1],c))
    return out


def integer_root(n, k):
    if k<=0 or n<0:
        raise ValueError("expected positive index and nonnegative integer")
    if n<2: return n
    hi=1<<((n.bit_length()+k-1)//k)
    lo=1
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k<=n:lo=mid
        else:hi=mid
    return hi if hi**k<=n else lo


def lattice(n, m, c, radius):
    # For i>=m the row polynomial is X^(i-m) (X+c)^m.
    count=2*m+1
    cp=powers(c,m)
    xp=[radius**j for j in range(count)]
    rows=[]
    for i in range(count):
        k=min(i,m)
        start=i-k
        nf=n**(m-k)
        row=[0]*(2*count)
        for j in range(k+1):
            a,b=scale(nf*comb(k,j)*xp[start+j],cp[k-j])
            row[2*(j+start):2*(j+start)+2]=[a,b]
        times_w=[]
        for j in range(0,2*count,2):
            a,b=row[j:j+2]
            times_w.extend((-b,a-b))
        rows.extend((row,times_w))
    return rows


def translate(poly, offset):
    # Coefficients of poly(T+offset), in increasing order.
    n=len(poly)
    powers_c=powers(offset,n-1)
    q=[ZERO]*n
    for i,p in enumerate(poly):
        for j in range(i+1):
            q[j]=add(q[j],scale(comb(i,j),mul(p,powers_c[i-j])))
    while len(q)>1 and q[-1]==ZERO:q.pop()
    return q


def verified_polynomial(n,m,c,radius,scaled_row):
    """Return Q(T)=P(T-c) if this row proves Q(alpha)=0 on the disk."""
    coeff=[]
    sum_ceil=0
    sum_squares=0
    for j in range(len(scaled_row)//2):
        u,v=scaled_row[2*j:2*j+2]
        xj=radius**j
        if u%xj or v%xj:return None
        coeff.append((u//xj,v//xj))
        length2=u*u-u*v+v*v
        r=isqrt(length2)
        sum_ceil+=r+(r*r!=length2)
        sum_squares+=length2
    while coeff and coeff[-1]==ZERO:coeff.pop()
    if len(coeff)<2:return None
    bound2=min(sum_ceil**2,len(coeff)*sum_squares)
    if bound2>=n**m:return None
    q=translate(coeff,scale(-1,c))
    # This check is independent of the lattice-reduction implementation.
    for j,(u,v) in enumerate(q[:m]):
        divisor=n**(m-j)
        if u%divisor or v%divisor:return None
    return q,bound2


def disk_certificate(n,m,c,radius,reduce_rows=None):
    rows=lattice(n,m,c,radius)
    if reduce_rows is None:
        reduced=Matrix(rows).lll(delta=Rational(3,4)).tolist()
    else:
        reduced=reduce_rows(rows)
    for v in sorted(reduced,key=lambda a:sum(k*k for k in a)):
        result=verified_polynomial(n,m,c,radius,list(map(int,v)))
        if result is not None:return result
    return None


def eval_mod(coeff, t, ell):
    acc=0
    for d in reversed(coeff):acc=(acc*t+d)%ell
    return acc


def empty_mod_prime(q,n):
    # Under the two embeddings of w, the images of alpha multiply to N.
    for ell,w in SPLIT_PRIMES:
        if n%ell==0:continue
        a=[(u+v*w)%ell for u,v in q]
        b=[(u-v*(1+w))%ell for u,v in q]
        for t in range(1,ell):
            if eval_mod(a,t,ell)==0 and eval_mod(b,n*pow(t,-1,ell)%ell,ell)==0:
                break
        else:return ell
    return None


def trace_polynomial(q, n):
    # U(T)=Q(T)*conj(Q)(T) is rational. A point alpha=a-b*w has
    # minimal polynomial T²-zT+N with z=2a+b. Both remainder coefficients
    # of U(T) modulo that polynomial must vanish at the actual trace z.
    u=[ZERO]*(2*len(q)-1)
    for i,a in enumerate(q):
        for j,b in enumerate(q):
            u[i+j]=add(u[i+j],mul(a,conj(b)))
    assert all(v==0 for _,v in u)
    az=Poly(0,Z,domain=ZZ)
    bz=Poly(0,Z,domain=ZZ)
    variable=Poly(Z,Z,domain=ZZ)
    for val,_ in reversed(u):
        az,bz=variable*az+bz,Poly(val,Z,domain=ZZ)-az.mul_ground(n)
    return az.gcd(bz).primitive()[1]


def possible_traces(q,n):
    g=trace_polynomial(q,n)
    if g.is_zero:raise ArithmeticError("unexpected identically zero norm remainder")
    if g.degree()<=0:return []
    if g.degree()==1:
        den,num=map(int,g.all_coeffs())
        return [-num//den] if num%den==0 else []
    candidates=set()
    for (a,b),_ in g.intervals(eps=Rational(1,3)):
        candidates.update(z for z in range(int(ceiling(a)),int(floor(b))+1) if g.eval(z)==0)
    return sorted(candidates)


def from_trace(n,z,lo,hi):
    value=4*n-z*z
    if z<=0 or value<0 or value%3:return None
    b=isqrt(value//3)
    if not lo<=b<=hi or 3*b*b!=value or (z-b)%2:return None
    a=(z-b)//2
    if a>=b and a*a+a*b+b*b==n:return (a,b)
    return None


def point_scan(n,lo,hi):
    out=[]
    for b in range(lo,hi+1):
        s=4*n-3*b*b
        z=isqrt(s)
        if z*z==s and (z-b)%2==0:
            a=(z-b)//2
            if a>=b:out.append((a,b))
    return out


def factor_from_points(n,points):
    """Return a verified split if the determinants of two distinct points reveal it."""
    for (a,b),(c,d) in combinations(points,2):
        g=gcd(a*d-b*c,n)
        if 1<g<n:return tuple(sorted((g,n//g)))
    return None


@dataclass
class Counts:
    planned_blocks:int=0
    lll_calls:int=0
    certified_blocks:int=0
    mod_empty:int=0
    exact_intersections:int=0
    divisions:int=0
    singleton_scans:int=0
    largest_certified_span:int=0


def run_block(n,m,lo,hi,stats,reduce_rows=None):
    if not (1<=lo<=hi<=isqrt(n//3)):raise ValueError("block outside norm sector")
    b=(lo+hi)//2
    # A nearest lattice center at this b. Along the sector |d alpha / db|<=1.
    a=(isqrt(4*n-3*b*b)-b+1)//2
    c=(a,-b)
    radius=max(b-lo,hi-b)+1
    stats.lll_calls+=1
    cert=disk_certificate(n,m,c,radius,reduce_rows)
    if cert is None:
        if lo==hi:
            stats.singleton_scans+=1
            return point_scan(n,lo,hi)
        stats.divisions+=1
        return (run_block(n,m,lo,b,stats,reduce_rows)+
                run_block(n,m,b+1,hi,stats,reduce_rows))
    q,bound2=cert
    assert bound2<n**m
    stats.certified_blocks+=1
    stats.largest_certified_span=max(stats.largest_certified_span,hi-lo+1)
    if empty_mod_prime(q,n) is not None:
        stats.mod_empty+=1
        return []
    stats.exact_intersections+=1
    out=[]
    for z in possible_traces(q,n):
        point=from_trace(n,z,lo,hi)
        if point is not None:out.append(point)
    return sorted(out,key=lambda p:p[1])


def block_width(n, m):
    return 2 * max(1, integer_root(n**m, 4*m+2)) - 1


def search(n,m=2,*,reduce_rows=None,max_blocks=None):
    if n<1 or m<1:raise ValueError("N and multiplicity must be positive")
    stats=Counts()
    # A trial radius at the proved power. Certificates are always checked;
    # subdivision handles constants, including small N.
    step=block_width(n,m)
    end=isqrt(n//3)
    if max_blocks is not None:
        if max_blocks < 0:
            raise ValueError("max_blocks must be nonnegative")
        end=min(end,step*max_blocks)
    ans=[]
    for lo in range(1,end+1,step):
        stats.planned_blocks+=1
        ans.extend(run_block(n,m,lo,min(lo+step-1,end),stats,reduce_rows))
    return ans,stats


if __name__=="__main__":
    import argparse
    from dataclasses import asdict
    parser=argparse.ArgumentParser(description="List canonical Eisenstein norm representations.")
    parser.add_argument("N",type=int)
    parser.add_argument("-m",type=int,default=2,help="positive lattice multiplicity")
    args=parser.parse_args()
    start=perf_counter()
    pts,stats=search(args.N,args.m)
    print(dict(N=args.N,m=args.m,points=pts,factors=factor_from_points(args.N,pts),
               counts=asdict(stats),seconds=perf_counter()-start))
