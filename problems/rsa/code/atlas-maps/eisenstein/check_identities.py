"""Independent small checks for the determinant, witness extraction and residue counts."""
from itertools import product
from math import gcd, prod

from sympy import Matrix

from eisenstein_blocks import lattice, factor_from_points, search
from residue_tradeoff import compatible


def main():
    for n,m,radius in product((91,217),range(1,5),(1,3)):
        r=2*m+1
        rows=lattice(n,m,(7,-2),radius)
        assert abs(Matrix(rows).det())==(n**(m*(m+1)//2)*radius**(r*(r-1)//2))**2
    pts,_=search(41449,2)
    assert pts==[(200,7),(123,112)] and factor_from_points(41449,pts)==(181,229)
    primes=(3,5,7,11,13)
    M=prod(primes)
    n,p,q=41449,229,181
    units=[u for u in range(M) if gcd(u,M)==1]
    signature=lambda u:tuple(pow(u,(l-1)//2,l) for l in primes)
    same=[u for u in units if signature(u)==signature(p)]
    _,classes=compatible(n,primes,p+q)
    assert (len(units),len(same),len(classes)) == (5760,180,16)
    assert sorted(u for u in units if (u*u-(p+q)*u+n)%M==0)==classes
    assert 703%105==1333%105==73
    assert (37*19,43*31)==(703,1333) and signature(37)[:3]==signature(43)[:3]
    assert ((37+19)%105,(43+31)%105)==(56,74)
    print("16 exact determinant checks, 41449 factorization, CRT classes and collision verified.")


if __name__=="__main__":
    main()
