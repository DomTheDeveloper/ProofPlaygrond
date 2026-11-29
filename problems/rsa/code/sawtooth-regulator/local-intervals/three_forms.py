"""Lehmer and Lehmer's three forms for N = 11 (mod 24), with exact local tests."""
from math import gcd, isqrt
from norm3 import convergent, interval, root_bounds, sixth_root


def charts(n):
    if n < 1 or n % 24 != 11:
        raise ValueError('requires positive N = 11 mod 24')
    yield 'F:x', isqrt(n//2)
    for form, m, weight in [('B', n, 2), ('H', 2*n, 6)]:
        yield form+':x', isqrt(m//2)
        yield form+':y', isqrt((m-1)//(2*weight))


def block(n, chart, left, right, radius):
    """List all representations in a short coordinate block in a specified chart."""
    if not radius**6 <= n < (radius+1)**6 or not 1 <= left <= right <= dict(charts(n))[chart]:
        raise ValueError('invalid block or sixth root')
    if right-left > 2*(radius//4):
        raise ValueError('block exceeds the proven two-level radius')
    name, coordinate = chart.split(':')
    if radius < 4:
        if name == 'F':
            m,a,b = n, -1, 3
        else:
            m,a,b = (n,1,2) if name == 'B' else (2*n,1,6)
            if coordinate == 'y':
                a,b = b,a
        value = m-a*left*left
        dep = isqrt(value//b)
        point = (left,dep) if coordinate == 'x' else (dep,left)
        return ([point] if b*dep*dep == value else []), 1
    if name == 'F':
        points, tests = interval(n, left, right, radius)
        assert tests <= 2
        return points, tests
    m, weight = (n,2) if name == 'B' else (2*n,6)
    a,b = (1,weight) if coordinate == 'x' else (weight,1)
    mid = (left+right)//2
    _, denom = root_bounds(b*(m-a*mid*mid), 1)
    u,v = convergent(a*mid, denom, radius)
    det = a*v*v+b*u*u
    low_left, high_left = root_bounds(v*v*(m-a*left*left), b)
    low_right, high_right = root_bounds(v*v*(m-a*right*right), b)
    first = min(high_left + u*left, high_right + u*right)
    last = max(low_left + u*left, low_right + u*right)
    vertex = b*u*u*m
    if a*det*left*left <= vertex <= a*det*right*right:
        last, _ = root_bounds(det*m, a*b)
    tests = max(0,last-first+1)
    assert tests <= 2
    points = []
    for k in range(first,last+1):
        square = det*m-a*b*k*k
        if square < 0:
            continue
        z = isqrt(square)
        if z*z != square:
            continue
        for signed in ((z,-z) if z else (0,)):
            x,xr = divmod(v*signed+b*u*k,det)
            y,yr = divmod(a*v*k-u*signed,det)
            if not xr and not yr and left <= x <= right and y > 0:
                assert a*x*x+b*y*y == m
                points.append((x,y) if coordinate == 'x' else (y,x))
    return points, tests


def solve(n):
    """Round-robin exact sweep of the five charts. Does not read prime labels."""
    radius = sixth_root(n)
    size = 2*(radius//4)+1
    domains = list(charts(n))
    by_form = {'B': [], 'F': [], 'H': []}
    blocks = tests = 0
    for start in range(1,max(end for _,end in domains)+1,size):
        for chart,end in domains:
            if start > end:
                continue
            points,used = block(n,chart,start,min(end,start+size-1),radius)
            blocks += 1
            tests += used
            form = chart[0]
            for x,y in points:
                for a,b in by_form[form]:
                    divisor = gcd(x*b-y*a,n)
                    if 1 < divisor < n:
                        return dict(n=str(n), factors=sorted([divisor,n//divisor]), form=form,
                                    points=[(a,b),(x,y)], blocks=blocks, levels=tests)
                by_form[form].append((x,y))
    return dict(n=str(n), factors=[], points=by_form, blocks=blocks, levels=tests)
