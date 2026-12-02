#!/usr/bin/env python3
"""Bounded exact arithmetic audits, by Dom the Developer.

This script compares known toy prime pairs; it is not a factor-recovery
procedure for unknown large inputs. Interpolation is a finite data fit.
"""
from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path
import json


def primes_below(b):
    return [p for p in range(2,b)
            if all(p % d for d in range(2,isqrt(p)+1))]


def newton_fit(xs, ys):
    differences = list(map(Fraction,ys))
    coefficients = []
    for k in range(len(xs)):
        coefficients.append(differences[0])
        differences = [(differences[i+1]-differences[i])/(xs[i+k+1]-xs[i])
                       for i in range(len(differences)-1)]
    for x,y in zip(xs,ys):
        value = coefficients[-1]
        for k in reversed(range(len(coefficients)-1)):
            value = value*(x-xs[k])+coefficients[k]
        assert value == y
    degree = max(i for i,c in enumerate(coefficients) if c)
    return {'degree':degree,
            'newton_nonzero_coefficients':sum(bool(c) for c in coefficients),
            'largest_newton_numerator_bits':max(abs(c.numerator).bit_length()
                                               for c in coefficients),
            'largest_newton_denominator_bits':max(c.denominator.bit_length()
                                                 for c in coefficients),
            'all_interpolation_values_verified':True}


def interpolation_audit(n):
    ps=primes_below(1<<n)
    rows=sorted((p*q,p,q) for q,p in combinations(ps,2))
    xs=[r[0] for r in rows]
    return {'operand_width':n, 'prime_count':len(ps), 'pairs':len(rows),
            'larger_factor':newton_fit(xs,[r[1] for r in rows]),
            'smaller_factor':newton_fit(xs,[r[2] for r in rows]),
            'sum':newton_fit(xs,[r[1]+r[2] for r in rows])}


def odd_low_bits():
    rows=[]
    for p in range(1,16,2):
        for q in range(1,16,2):
            a,b,c=[(p>>i)&1 for i in (1,2,3)]
            d,e,f=[(q>>i)&1 for i in (1,2,3)]
            prediction=1+2*(a^d)+4*(b^e)+8*(c^f^((a^b)&(d^e)))
            assert prediction == p*q%16
            rows.append({'p_mod_16':p,'q_mod_16':q,
                         'N_mod_16':prediction})
    return {'odd_residue_pairs':len(rows),'all_passed':True,'rows':rows}


def affine_obstruction():
    rows=[(7,3),(7,5),(11,3),(11,5)]
    input_xor=output_xor=0
    for p,q in rows:
        input_xor^=(p<<4)|q
        output_xor^=p*q
    assert input_xor==0 and output_xor==32
    return {'operand_width':4,'pairs':rows,
            'packed_input_xor':input_xor,'product_xor':output_xor,
            'consequence':'No affine reversible map fits every promised pair.'}


if __name__=='__main__':
    result={'interpolation':[interpolation_audit(n) for n in range(2,7)],
            'odd_low_bits':odd_low_bits(),
            'affine_obstruction':affine_obstruction(),
            'scope':['Fits use all distinct prime pairs below2^n.',
                     'Degrees are exact for these finite data sets.',
                     'Coefficient sizes describe the Newton basis only.',
                     'No inference that polynomial degree lower-bounds circuit size.']}
    (Path(__file__).resolve().parents[2] / 'artifacts' / 'reverse-route-atlas' / 'polynomial_audit' / 'polynomial_audit_results.json').write_text(
        json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='odd_low_bits'},indent=2))
