"""Recheck a claimed result using its product, exact endpoints and finite budgets."""
import argparse
import json
from fractions import Fraction
from pathlib import Path
from sympy import isprime, primerange
from giant_regulator import giant_regulator
from jump_eval import isolate_h
from midpoint import Infrastructure
from unit_index import divide_if_unit


def identity_inside(n, bounds):
    lo,hi=bounds
    if not 0<lo<hi:
        raise ValueError('expected an interval of positive width and distance')
    mid=(lo+hi)/2
    width=hi-lo
    shifts=(int(mid)+1).bit_length()
    precision=max(100,width.denominator.bit_length()-width.numerator.bit_length()+shifts+64)
    infra=Infrastructure(n,precision)
    state=infra.first()
    target=mid.numerator*infra.scale//mid.denominator
    for j in range(shifts,-1,-1):
        if j<shifts:
            state=infra.square(state)
        state=infra.bracket(state,target>>j)
    # The target is much narrower than local spacing. Test neighboring exact ideals.
    for s in (state,infra.forward(state),infra.backward(state)):
        if (s.p,s.q)==(infra.root,1):
            a,b=Fraction(s.lo,infra.scale),Fraction(s.hi,infra.scale)
            if lo<=a<=b<=hi:
                return a,b
    raise ArithmeticError('could not place an identity distance inside the published interval')


def verify(record, digits=70):
    n=record['n']
    babies,giants=record['coverage_budgets']
    proof=giant_regulator(n,babies,giants,40)
    if record.get('R') is None:
        if proof.lower_bound<record['R_strict_lower'] or proof.regulator is not None:
            raise ArithmeticError('regulator coverage check failed')
        a=record['fermat_witness']
        if not (1<a<n and pow(a,n-1,n)!=1 and n%4==3):
            raise ArithmeticError('compositeness witness failed')
        if record['T_strict_lower']!=2*record['R_strict_lower']:
            raise ArithmeticError('incorrect product lower bound')
        return 0

    reg=tuple(map(Fraction,record['R']))
    tight=identity_inside(n,reg)
    floor=proof.lower_bound
    if proof.regulator:
        if max(proof.regulator[0],tight[0])>min(proof.regulator[1],tight[1]):
            raise ArithmeticError('first collision differs from the reported identity')
    elif floor<=0:
        raise ArithmeticError('insufficient positive regulator lower bound')
    tests=0
    if proof.regulator is None:
        for ell in primerange(2,int(tight[1]//floor)+1):
            tests+=1
            if divide_if_unit(n,tight,ell,floor) is not None:
                raise ArithmeticError('reported unit is a proper power')

    args=record.get('analytic_options',{})
    result=isolate_h(n,reg,digits,**args)
    if result.get('h')!=record['h']:
        raise ArithmeticError('class-number check failed')
    if list(map(Fraction,result['T']))!=list(map(Fraction,record['T'])):
        raise ArithmeticError('product endpoints disagree')
    p,q=record['factors']
    if not (1<p<q<(1<<64) and p*q==n and isprime(p) and isprime(q)):
        raise ArithmeticError('prime factor check failed')
    return tests


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('number',help='an input integer from jump_results.json, "large" or "all"')
    args=parser.parse_args()
    records=json.loads(Path(__file__).with_name('jump_results.json').read_text())['cases']
    selected=records if args.number=='all' else [r for r in records if str(r['n'])==args.number or
                                                   (args.number=='large' and r.get('R') is None)]
    if not selected:
        parser.error('no matching result in jump_results.json')
    for record in selected:
        print('verified',record['n'],'prime-index exclusions',verify(record),flush=True)
