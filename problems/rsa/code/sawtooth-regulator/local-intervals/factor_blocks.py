"""Exact factor membership in blocks anywhere above sqrt(N), using a rational tangent."""

from math import isqrt
from norm3 import ceildiv, convergent, root_bounds, sixth_root


def solutions(n, u, v, first, last, left, right):
    hits = []
    for k in range(first,last+1):
        if not u:
            q, rem = divmod(k,v)
            if rem == 0 and q and n%q == 0 and left <= n//q <= right:
                hits.append((n//q,q))
            continue
        square = k*k-4*u*v*n
        if square < 0:
            continue
        z=isqrt(square)
        if z*z != square:
            continue
        for signed in ((z,-z) if z else (0,)):
            p, rem = divmod(k+signed,2*u)
            if not rem and left <= p <= right and n%p == 0:
                hits.append((p,n//p))
    return sorted(hits)


def membership(n,left,right,radius=None):
    """Test any given closed factor interval with at most two discriminants in the stated width."""
    radius=sixth_root(n) if radius is None else radius
    if not (1 < left <= right < n and left*left >= n and radius**6<=n<(radius+1)**6):
        raise ValueError('invalid factor interval above sqrt(N)')
    if right-left>2*(radius//2):
        raise ValueError('exceeds the uniform two-test width')
    mid=(left+right)//2
    u,v=convergent(n,mid*mid,radius)
    a=u*left*left+v*n
    b=u*right*right+v*n
    first=min(ceildiv(a,left),ceildiv(b,right))
    last=max(a//left,b//right)
    if u and u*left*left <= v*n <= u*right*right:
        _,first=root_bounds(4*u*v*n,1)
    assert max(0,last-first+1)<=2
    return solutions(n,u,v,first,last,left,right),max(0,last-first+1),u,v


def tangent(n,u,v,levels,left,right):
    """Return the exact sublevel interval and all its factor pairs."""
    _,first=root_bounds(4*u*v*n,1)
    top=first+levels-1
    edge=isqrt(top*top-4*u*v*n)
    lo=max(left,ceildiv(top-edge,2*u))
    hi=min(right,(top+edge)//(2*u))
    return lo,hi,solutions(n,u,v,first,top,lo,hi)


def farey_unit(limit):
    a,b,c,d=0,1,1,limit
    while a<=b:
        yield a,b
        step=(limit+b)//d
        a,b,c,d=c,d,step*c-a,step*d-b
