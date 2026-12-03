"""Certified integer-divisor windows by a finite Howgrave--Graham lattice.

A failed heuristic or an exhausted budget is UNKNOWN, never EMPTY.
For every divisor d in a window [c-X,c+X], f(z)=prod(z+c) is 0 mod d
at z=d-c. Each lattice basis polynomial N**(m-i)*f**i*z**j
is therefore 0 mod d**m. An integer linear combination with scaled
L1 coefficient norm strictly below (min(c)-X)**m must vanish over Z
at every such offset. Exact Sturm isolation exhausts its integer roots.
The construction is classical small-root machinery, not global factoring.
"""
from fractions import Fraction as Q
from math import gcd, lcm


def _mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return c


def _basis(n, centers, X, m, t):
    f = [1]
    for c in centers:
        f = _mul(f, [c, 1])
    d = len(centers)
    dim = d*m+t
    powers = [X**j for j in range(dim)]
    rows, p = [], [1]
    for i in range(m+1):
        for j in range(t if i == m else d):
            row = [0]*dim
            for k, v in enumerate(p):
                row[j+k] = v*n**(m-i)*powers[j+k]
            rows.append(row)
        p = _mul(p, f)
    return rows, powers


def _lll(A, cap):
    B = [r[:] for r in A]
    n = len(B)
    mu = [[Q(0)]*n for _ in B]
    norm, bs = [Q(0)]*n, []
    for i, row in enumerate(B):
        w = list(map(Q, row))
        for j in range(i):
            mu[i][j] = sum(a*b for a, b in zip(row, bs[j]))/norm[j]
            w = [a-mu[i][j]*b for a, b in zip(w, bs[j])]
        bs.append(w)
        norm[i] = sum(a*a for a in w)
    def reduce(k, j):
        if abs(mu[k][j]) <= Q(1,2):
            return
        q = round(mu[k][j])
        B[k] = [a-q*b for a, b in zip(B[k], B[j])]
        mu[k][j] -= q
        for h in range(j):
            mu[k][h] -= q*mu[j][h]
    k, steps = 1, 0
    while k < n and steps < cap:
        steps += 1
        reduce(k, k-1)
        if norm[k] >= (Q(3,4)-mu[k][k-1]**2)*norm[k-1]:
            for j in range(k-2, -1, -1):
                reduce(k, j)
            k += 1
        else:
            z = mu[k][k-1]
            nb = norm[k]+z*z*norm[k-1]
            mu[k][k-1] = z*norm[k-1]/nb
            norm[k] = norm[k-1]*norm[k]/nb
            norm[k-1] = nb
            B[k], B[k-1] = B[k-1], B[k]
            for j in range(k-1):
                mu[k][j], mu[k-1][j] = mu[k-1][j], mu[k][j]
            for i in range(k+1, n):
                v = mu[i][k]
                mu[i][k] = mu[i][k-1]-z*v
                mu[i][k-1] = v+mu[k][k-1]*mu[i][k]
            k = max(1,k-1)
    return B, steps


def _member(A, row):
    """Independent triangular integer back-substitution, not an LLL assumption."""
    w = row[:]
    for i in reversed(range(len(A))):
        q, r = divmod(w[i], A[i][i])
        if r:
            return False
        for j in range(i+1):
            w[j] -= q*A[i][j]
    return not any(w)


def _trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def _primitive(a):
    if not a:
        return []
    a = list(map(Q, a))
    den = lcm(*(v.denominator for v in a))
    a = [int(v*den) for v in a]
    g = gcd(*a)
    return [v//g for v in a] if g else []


def _divmod(a, b):
    a = _trim(list(map(Q, a)))
    q = [Q(0)]*max(0, len(a)-len(b)+1)
    while a and len(a) >= len(b):
        j = len(a)-len(b)
        c = a[-1]/b[-1]
        q[j] = c
        for i, v in enumerate(b):
            a[i+j] -= c*v
        _trim(a)
    return _trim(q), a


def _derivative(a):
    return [i*a[i] for i in range(1,len(a))]


def _sturm(a):
    a = _primitive(_trim(list(a)))
    if not a:
        raise ValueError('zero polynomial has no finite root certificate')
    if len(a) == 1:
        return [a]
    g, h = a, _derivative(a)
    while h:
        _, r = _divmod(g,h)
        g, h = h, _primitive(r)
    p, r = _divmod(a,g)
    if r:
        raise ArithmeticError('squarefree division failed')
    p = _primitive(p)
    s = [p, _primitive(_derivative(p))]
    while len(s[-1]) > 1:
        _, r = _divmod(s[-2],s[-1])
        if not r:
            raise ArithmeticError('non-squarefree Sturm chain')
        s.append(_primitive([-v for v in r]))
    return s


def _variation(chain, twice_x):
    # Integer numerator of P(twice_x/2); no floating-point root guesses.
    signs = []
    for p in chain:
        v = sum(c*twice_x**i*2**(len(p)-1-i) for i,c in enumerate(p))
        if v:
            signs.append(1 if v>0 else -1)
    return sum(a!=b for a,b in zip(signs,signs[1:]))


def integer_roots(coefficients, lo, hi, cap=100000):
    """Exhaust integer roots in [lo,hi] or return None on node-budget exhaustion."""
    if lo>hi:
        return []
    chain = _sturm(coefficients)
    stack = [(lo,hi,_variation(chain,2*lo-1),_variation(chain,2*hi+1))]
    roots, nodes = [], 0
    while stack:
        a,b,va,vb = stack.pop()
        nodes += 1
        if nodes>cap:
            return None
        if va<vb:
            raise ArithmeticError('invalid Sturm variation')
        if va==vb:
            continue
        if a==b:
            if sum(c*a**i for i,c in enumerate(coefficients))==0:
                roots.append(a)
            continue
        mid=(a+b)//2
        vm=_variation(chain,2*mid+1)
        stack.extend(((mid+1,b,vm,vb),(a,mid,va,vm)))
    return sorted(roots)


def certified_windows(n, centers, X, *, m=2, t=None, lll_cap=30000, root_cap=100000):
    """Return (status, factor). EMPTY certifies the union, UNKNOWN proves nothing.

    Centers are public integers; windows must be contained in [2,n-1].
    One certified polynomial covers every window simultaneously. No secret
    labels, approximate norms, guessed roots or determinant-only bounds are used.
    """
    centers = list(centers)
    if not centers or X<1 or m<1 or min(centers)-X<2 or max(centers)+X>=n:
        return 'unknown', None
    if t is None:
        t = len(centers)*m+1
    if t<1 or len(centers)*m+t>16:
        return 'unknown', None
    A,powers = _basis(n,centers,X,m,t)
    rows,_ = _lll(A,lll_cap)
    threshold=(min(centers)-X)**m
    for row in sorted(rows,key=lambda r:sum(abs(v) for v in r)):
        norm=sum(abs(v) for v in row)
        if not 0<norm<threshold:
            continue
        if not _member(A,row) or any(v%p for v,p in zip(row,powers)):
            continue
        co=[v//p for v,p in zip(row,powers)]
        roots=integer_roots(co,-X,X,root_cap)
        if roots is None:
            return 'unknown',None
        for c in centers:
            for z in roots:
                d=c+z
                if 1<d<n and n%d==0:
                    return 'found',d
        return 'empty',None
    return 'unknown',None


def certified_interval(n, lo, hi, *, m=6):
    """Return a sound region status for proper integer divisors of n."""
    lo,hi=max(2,lo),min(n-1,hi)
    if lo>hi:
        return 'empty',None
    if hi-lo<=65536:
        for d in range(lo,hi+1):
            if n%d==0:
                return 'found',d
        return 'empty',None
    c=(lo+hi)//2
    X=max(c-lo,hi-c)
    # Symmetric enclosure may extend one integer outside requested interval.
    status,d=certified_windows(n,[c],X,m=m)
    if status=='found' and not lo<=d<=hi:
        return 'unknown',None
    return status,d
