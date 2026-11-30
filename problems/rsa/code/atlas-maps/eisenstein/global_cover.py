"""Find every integer coordinate where one Eisenstein polynomial is small enough."""
from dataclasses import dataclass
from math import isqrt

from sympy import Poly, Rational, ZZ, ceiling, floor, symbols

from eisenstein_blocks import (ZERO, add, conj, disk_certificate, empty_mod_prime, factor_from_points,
                              from_trace, integer_root, mul, point_scan, possible_traces, scale)

B=symbols("b")


def sublevel_form(q,n,m):
    """Return U,V with U(b)+V(b)*sqrt(4N-3b²)=2(|Q(alpha(b))|²-N^m)."""
    zero=Poly(0,B,domain=ZZ)
    one=Poly(1,B,domain=ZZ)
    bb=Poly(B,B,domain=ZZ)
    dd=Poly(4*n-3*B**2,B,domain=ZZ)
    cc=[]
    for k in range(len(q)):
        c=ZERO
        for j in range(len(q)-k):
            c=add(c,scale(n**j,mul(q[j+k],conj(q[j]))))
        cc.append(c)
    assert cc[0][1]==0
    u=one.mul_ground(2*(cc[0][0]-n**m))
    v=zero
    # Coefficients in the real quadratic extension with basis 1,z, z²=dd.
    # S_k=alpha^k+conj(alpha)^k; T_k=(alpha^k-conj(alpha)^k)/(alpha-conj(alpha)).
    s0=(one.mul_ground(2),zero)
    s1=(zero,one)
    t0=(zero,zero)
    t1=(one,zero)
    def advance(x,y):
        return (dd*y[1]-x[0].mul_ground(n),y[0]-x[1].mul_ground(n))
    for a,b in cc[1:]:
        u+=s1[0].mul_ground(2*a-b)+(bb*t1[0]).mul_ground(3*b)
        v+=s1[1].mul_ground(2*a-b)+(bb*t1[1]).mul_ground(3*b)
        s0,s1=s1,advance(s0,s1)
        t0,t1=t1,advance(t0,t1)
    return u,v,dd


def strict_negative(u,v,d):
    if v==0:return u<0
    if v>0:return u<0 and u*u>v*v*d
    return u<=0 or u*u<v*v*d


def sublevel_ranges(q,n,m):
    """All inclusive integer b-intervals in the sector meeting the strict magnitude test."""
    u,v,d=sublevel_form(q,n,m)
    w=u*u-d*v*v
    last=isqrt(n//3)
    if not last or w.is_zero:return []
    cuts={1,last+1}
    if w.degree()>0:
        for (a,b),_ in w.intervals(eps=Rational(1,3),inf=1,sup=last):
            for x in range(int(floor(a))-1,int(ceiling(b))+3):
                if 1<=x<=last+1:cuts.add(x)
    endpoints=sorted(cuts)
    result=[]
    for l,r in zip(endpoints,endpoints[1:]):
        if strict_negative(int(u.eval(l)),int(v.eval(l)),4*n-3*l*l):
            if result and result[-1][1]==l-1:result[-1]=(result[-1][0],r-1)
            else:result.append((l,r-1))
    return result


def subtract(pending,covered):
    """Subtract two sorted disjoint inclusive interval lists."""
    res=[]
    i=0
    for lo,hi in pending:
        while i<len(covered) and covered[i][1]<lo:i+=1
        j=i
        while j<len(covered) and covered[j][0]<=hi:
            a,b=covered[j]
            if lo<a:res.append((lo,a-1))
            lo=max(lo,b+1)
            if lo>hi:break
            j+=1
        if lo<=hi:res.append((lo,hi))
    return res


@dataclass
class GlobalCounts:
    calls:int=0
    certificates:int=0
    singleton_scans:int=0
    degrees_used:int=0
    remote_disconnected_certificates:int=0
    coordinates_covered:int=0
    outside_initial_block:int=0
    max_components:int=0
    max_pending:int=0


def search_global(n,m=2,*,reduce_rows=None,log=None):
    if n<1 or m<1:raise ValueError("positive N and m required")
    last=isqrt(n//3)
    x=max(1,integer_root(n**m,4*m+2))
    pending=[(1,last)] if last else []
    pts=set()
    stats=GlobalCounts()
    left=last
    while pending:
        stats.max_pending=max(stats.max_pending,len(pending))
        lo,edge=pending[0]
        hi=min(edge,lo+2*x-2)
        while True:
            b=(hi+lo)//2
            a=(isqrt(4*n-3*b*b)-b+1)//2
            radius=max(b-lo,hi-b)+1
            stats.calls+=1
            cert=disk_certificate(n,m,(a,-b),radius,reduce_rows)
            if cert is not None or hi==lo:break
            hi=b
        if cert is None:
            pts.update(point_scan(n,lo,lo))
            stats.singleton_scans+=1
            covered=[(lo,lo)]
        else:
            q,bound2=cert
            covered=sublevel_ranges(q,n,m)
            assert any(a<=lo and hi<=b for a,b in covered),(n,m,lo,hi,covered,q)
            positions=[j for j,c in enumerate(q) if c!=ZERO]
            width=positions[-1]-positions[0]
            assert width>0
            stats.certificates+=1
            stats.degrees_used+=width
            stats.max_components=max(stats.max_components,len(covered))
            stats.remote_disconnected_certificates+=int(len(covered)>1)
            if empty_mod_prime(q,n) is None:
                for z in possible_traces(q,n):
                    pt=from_trace(n,z,1,last)
                    if pt is not None:pts.add(pt)
            if log is not None:
                log.append(dict(seed_block=[lo,hi],radius=radius,m=m,
                                q=q,certified_bound_squared=bound2,ranges=covered))
        pending=subtract(pending,covered)
        newleft=sum(b-a+1 for a,b in pending)
        assert newleft<left
        if cert is not None:
            fresh=left-newleft
            stats.coordinates_covered+=fresh
            stats.outside_initial_block+=fresh-(hi-lo+1)
        left=newleft
    return sorted(pts,key=lambda p:p[1]),stats


if __name__=="__main__":
    import argparse
    from dataclasses import asdict
    parser=argparse.ArgumentParser()
    parser.add_argument("N",type=int)
    parser.add_argument("-m",type=int,default=2)
    args=parser.parse_args()
    pts,stats=search_global(args.N,args.m)
    print(dict(N=args.N,m=args.m,representations=pts,factors=factor_from_points(args.N,pts),
               counts=asdict(stats)))
