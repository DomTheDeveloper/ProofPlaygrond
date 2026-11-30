"""Finite exact checks for the Padé identities and the missing-bit equation."""
from fractions import Fraction as F
from itertools import product
from math import isqrt

def hypergeom(degree, other, total):
    coeffs = [F(1)]
    for j in range(1, degree + 1):
        coeffs.append(coeffs[-1] * (j-1-degree) * (j-1+other) / ((j-1-total)*j))
    return coeffs

def pair(r, s):
    return (hypergeom(s, -r-F(1,2), r+s), hypergeom(r, F(1,2)-s, r+s))

def convolution(a, b, n):
    return sum(a[i]*b[n-i] for i in range(len(a)) if 0 <= n-i < len(b))

def pade():
    series = [F(1)]
    for i in range(1, 30):
        series.append(series[-1]*(i-1-F(1,2))/i)
    for r,s in product(range(1,11),repeat=2):
        p,q = pair(r,s)
        t = r+s
        for n in range(t+1):
            assert convolution(series,q,n) == (p[n] if n<len(p) else 0)
        pp,qq = pair(r+1,s+1)
        det = [convolution(pp,q,n)-convolution(p,qq,n) for n in range(t+2)]
        assert not any(det[:-1]) and det[-1]
    print("100 rational Pade pairs: contact orders and adjacent determinants verified")

def squares():
    direct = {n for n in range(3,500001,2) if bin(n*n)[2:].count('0') == 4}
    represented = set()
    for length in range(4,(500000**2).bit_length()+1):
        for b in range(4,length-1):
            for a in range(3,b):
                v = 2**length-2**b-2**a-7
                n = isqrt(v)
                if n*n == v and n <= 500000:
                    represented.add(n)
    assert represented == direct
    print("Odd four-zero roots through 500000, even length:",
          sorted(n for n in direct if (n*n).bit_length()%2 == 0))

if __name__ == '__main__':
    pade()
    squares()
