"""Integer-polynomial decoding with the complete carry sequence supplied.

The practical example uses SymPy. The complexity statement in the notes uses
the Lenstra--Lenstra--Lovász theorem for primitive integer polynomials.
"""
from carry_math import outgoing_carries


def decode_full(n,width,outgoing):
    from sympy import Poly, ZZ, symbols
    x=symbols('x')
    outgoing=tuple(outgoing)
    if len(outgoing)!=2*width or outgoing[0]!=0 or outgoing[-1]!=0:
        return None
    incoming=0
    coeffs=[]
    for j,carry in enumerate(outgoing):
        if not 0<=carry<=width:
            return None
        raw=((n>>j)&1)+2*carry-incoming
        if not 0<=raw<=width:
            return None
        coeffs.append(raw)
        incoming=carry
    if coeffs[0]!=1 or coeffs[-1]!=0 or coeffs[-2]!=1:
        return None
    polynomial=Poly.from_list(coeffs[-2::-1],x,domain=ZZ)
    for factor, _ in polynomial.factor_list()[1]:
        value=abs(int(factor.eval(2)))
        if 1<value<n and n%value==0:
            return tuple(sorted((value,n//value)))
    return None


if __name__=='__main__':
    for p,q in ((11,13),(2837,3061),(32771,65521)):
        assert decode_full(p*q,p.bit_length(),outgoing_carries(p,q))==(p,q)
        print(p*q,p,q)
