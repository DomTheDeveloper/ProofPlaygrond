"""Regenerate root-free polynomials for the published arithmetic centers of #21."""

import argparse
from contextlib import contextmanager
import json
from math import comb
from time import perf_counter
from sympy import Matrix, primerange
from sympy.polys.matrices import lll
from grid import HERE, N, public_centers

CASES = {
    'midpoint-degree-4': ('midpoint-floor', 4, 400),
    'midpoint-degree-8': ('midpoint-floor', 8, 450),
    'midpoint-degree-12': ('midpoint-floor', 12, 467),
    'midpoint-degree-16': ('midpoint-floor', 16, 478),
    'whole-harmonic-degree-8': ('whole-harmonic', 8, 450),
    'transfer-19-degree-8': ('transfer-19', 8, 450),
    'transfer-20-degree-8': ('transfer-20', 8, 450),
}


@contextmanager
def rational_rounding():
    # The pure-Python SymPy 1.14 LLL uses math.floor. Keep its rational
    # nearest-integer step exact on this large input, within this process.
    previous = lll.mfloor
    lll.mfloor = lambda value: value.numerator // value.denominator
    try:
        yield
    finally:
        lll.mfloor = previous


def scaled_rows(center, degree, radius):
    m = degree // 2
    rows = []
    for i in range(degree + 1):
        power = min(i,m)
        shift = i-power
        row = [0]*(degree+1)
        for j in range(power+1):
            row[shift+j] = comb(power,j)*center**(power-j)*N**(m-power)
        # Subtract multiples of earlier triangular rows before scaling columns.
        for j in reversed(range(i)):
            diagonal = rows[j][j]
            multiple = (2*row[j]+diagonal)//(2*diagonal)
            row = [x-multiple*y for x,y in zip(row,rows[j])]
        rows.append(row)
    return [[value*radius**j for j,value in enumerate(row)] for row in rows]


def root_free_row(rows,center,radius,m):
    for row in sorted(rows,key=lambda vector: sum(map(abs,vector))):
        if sum(map(abs,row)) >= (center-radius)**m:
            continue
        coeff = [v//radius**j for j,v in enumerate(row)]
        for prime in primerange(2,600):
            if all(sum(c*pow(x,j,prime) for j,c in enumerate(coeff))%prime for x in range(prime)):
                return coeff,int(prime)
    return None


def generate(key):
    label,degree,bits = CASES[key]
    center = next(x for kind,_,x in public_centers() if kind == label)
    radius = 1 << bits
    rows = scaled_rows(center,degree,radius)
    top = max(abs(x).bit_length() for row in rows for x in row)
    size = degree+1
    clock = perf_counter()
    with rational_rounding():
        for shift in range(top-16,-1,-18):
            # The identity columns keep the rounded problem full rank. Only
            # the unimodular transformation is applied to the exact rows.
            short = [[int(i==j) for j in range(size)]+[x>>shift for x in row]
                     for i,row in enumerate(rows)]
            _,transform = Matrix(short).lll_transform()
            matrix = [[int(x) for x in row] for row in transform.tolist()]
            rows = [[sum(matrix[i][k]*rows[k][j] for k in range(size)) for j in range(size)]
                    for i in range(size)]
            witness = root_free_row(rows,center,radius,degree//2)
            if witness is not None:
                coeff,prime = witness
                data = {'estimate':label,'center':str(center),'radius':str(radius),'power':degree//2,
                        'coefficients':list(map(str,coeff)),'no_root_modulus':prime,'seconds':perf_counter()-clock}
                (HERE/(key+'.json')).write_text(json.dumps(data,indent=2)+'\n')
                return
    raise ArithmeticError('no qualifying root-free polynomial at this center')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case',choices=CASES)
    generate(parser.parse_args().case)
