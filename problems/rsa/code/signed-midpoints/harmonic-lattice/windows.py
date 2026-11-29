"""Find and independently verify midpoint exclusion certificates, from products alone."""
import argparse
import json
from math import isqrt
from pathlib import Path
from lattice import certificate, verify


def study(products):
    out = {}
    for key, decimal in products.items():
        n = int(decimal)
        upper = (1 << 1024)-1
        root_ceil = isqrt(n-1)+1
        t = (root_ceil+upper)//2
        radius = 1 << 339
        coeffs, factors = certificate(n,t,radius)
        # 710 > 1024 ln(2). This certifies a lower bound for the magnitude
        # of the earlier fixed-pivot sine-product sign, at an empty window.
        numerator = 16 * (radius+1) * (t-root_ceil)
        denominator = upper**2 * 710**2
        exponent = denominator.bit_length() - numerator.bit_length()
        if numerator << exponent < denominator:
            exponent += 1
        out[key] = {'cutoff':str(t), 'radius_bits':339,
                    'polynomial':[str(i) for i in coeffs],
                    'divisors_in_window':[str(i) for i in factors],
                    'sine_magnitude_ge_two_to_minus':None if factors else exponent}
    return out


def check(products, rows):
    assert products.keys() == rows.keys()
    for key,row in rows.items():
        n, t, radius = int(products[key]), int(row['cutoff']), 1 << row['radius_bits']
        upper = (1 << 1024)-1
        ceil_sqrt = isqrt(n-1)+1
        assert t == (ceil_sqrt+upper)//2
        factors = verify(n,t,radius,list(map(int,row['polynomial'])))
        assert factors == list(map(int,row['divisors_in_window']))
        if not factors:
            exponent = row['sine_magnitude_ge_two_to_minus']
            assert ((16 * (radius+1) * (t-ceil_sqrt)) << exponent) >= upper**2 * 710**2


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('products',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--verify',action='store_true')
    args = parser.parse_args()
    products=json.loads(args.products.read_text())
    if args.verify:
        check(products,json.loads(args.output.read_text()))
    else:
        rows=study(products); check(products,rows)
        args.output.write_text(json.dumps(rows,indent=2)+'\n')
