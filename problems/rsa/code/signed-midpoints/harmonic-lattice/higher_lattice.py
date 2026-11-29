"""Fraction-free LLL and independently checkable small-root interval certificates."""
from math import comb, gcd
from functools import reduce


def inner(x, y):
    return sum(a*b for a,b in zip(x,y))


def integer_lll(basis):
    """Exact LLL, delta=3/4. B[j] is the leading j-by-j Gram determinant."""
    d=len(basis)
    gram=[[inner(x,y) for y in basis] for x in basis]
    projected=[[0]*d for _ in basis]
    B=[1]
    for j in range(d):
        pivot=gram[j][j]
        if pivot<=0:
            raise ValueError('The basis must be independent')
        for i in range(j+1,d):
            projected[i][j]=gram[i][j]
        for i in range(j+1,d):
            for l in range(j+1,i+1):
                gram[i][l]=(pivot*gram[i][l]-gram[i][j]*gram[l][j])//B[j]
        B.append(pivot)
    k=1
    while k<d:
        for j in range(k-1,-1,-1):
            value=projected[k][j]
            denom=B[j+1]
            if 2*abs(value)<=denom:
                continue
            r=(2*value+denom)//(2*denom)
            basis[k]=[a-r*b for a,b in zip(basis[k],basis[j])]
            for l in range(j):
                projected[k][l]-=r*projected[j][l]
            projected[k][j]-=r*denom
        h=k-1
        cross=projected[k][h]
        next_det=B[h]*B[k+1]+cross**2
        if 4*next_det>=3*B[k]**2:
            k+=1
            continue
        basis[k],basis[h]=basis[h],basis[k]
        projected[k][:h],projected[h][:h]=projected[h][:h],projected[k][:h]
        for i in range(k+1,d):
            left,right=projected[i][h],projected[i][k]
            projected[i][h]=(cross*left+B[h]*right)//B[k]
            projected[i][k]=(B[k+1]*left-cross*right)//B[k]
        B[k]=next_det//B[k]
        k=max(1,k-1)
    return basis


def primitive(poly):
    p=poly.copy()
    while p and p[-1]==0:
        p.pop()
    if p:
        factor=reduce(gcd,p)
        if p[-1]<0:
            factor=-factor
        p=[a//factor for a in p]
    return p


def poly_gcd(a,b):
    a,b=primitive(a),primitive(b)
    while b:
        while len(a)>=len(b):
            lead=a[-1]; offset=len(a)-len(b)
            a=[b[-1]*c for c in a]
            for i,c in enumerate(b):
                a[offset+i]-=lead*c
            a=primitive(a)
        a,b=b,a
    return a


def possible_divisors(n,t,radius,g):
    if not g:
        raise ValueError('Zero polynomial')
    if len(g)==1:
        return []
    if len(g)==2:
        roots=[-g[0]//g[1]] if g[0]%g[1]==0 else []
    else:
        from sympy import Poly, Symbol
        x=Symbol('x')
        roots=[int(v) for v in Poly.from_list(g[::-1],gens=x).ground_roots() if v.is_Integer]
    return sorted(t+x for x in roots if abs(x)<=radius and t+x>1 and (t+x)**2>=n and n%(t+x)==0)


def verify(n,t,radius,m,polys):
    if not polys:
        raise ValueError('The certificate is empty')
    common=[]
    for c in polys:
        if not any(c) or len(c)>2*m+1:
            raise ValueError('Invalid degree or zero polynomial')
        for j in range(m):
            shifted=sum(comb(i,j)*c[i]*(-t)**(i-j) for i in range(j,len(c)))
            if shifted % n**(m-j):
                raise ValueError('Taylor coefficient fails the divisibility test')
        bound=sum(abs(v)*radius**i for i,v in enumerate(c))
        if bound**2>=n**m:
            raise ValueError('Polynomial size fails the bound')
        common=poly_gcd(common,c)
    return possible_divisors(n,t,radius,common)


def certificate(n,t,radius,m=2):
    d=2*m+1
    powers=[radius**i for i in range(d)]
    basis=[]
    for i in range(d):
        e=min(i,m); offset=i-e
        row=[0]*d
        for j in range(e+1):
            r=offset+j
            row[r]=powers[r]*n**(m-e)*comb(e,j)*t**(e-j)
        basis.append(row)
    short=integer_lll(basis)
    polys=[]; common=[]
    for row in short:
        if sum(map(abs,row))**2>=n**m:
            continue
        c=[value//scale for value,scale in zip(row,powers)]
        polys.append(c)
        common=poly_gcd(common,c)
        if len(common)<=2:
            break
    return polys,verify(n,t,radius,m,polys)
