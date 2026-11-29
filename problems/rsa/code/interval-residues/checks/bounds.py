"""Exact degree budget for universal unit congruences and finite LLL error guarantees."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, log2, prod
from pathlib import Path
import json, sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from decoder import best_parameters, guaranteed, balanced_bounds, coordinate, from_directions, damaged_bound


def prime_list(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(2, limit+1) if flags[p]]


def unit_exponent(p, degree):
    width = p-1
    total = 0
    while width <= degree:
        total += degree // width
        width *= p
    return total


def log_budget(D, precision=4096):
    lower = upper = Fraction(0)
    for p in prime_list(D+1):
        # floor(s*log2(p)) is an integer bit length, providing rigorous endpoints.
        val = (p**precision).bit_length()-1
        width = p-1
        while width<=D:
            lower += Fraction(val, precision*width)
            upper += Fraction(val+1, precision*width)
            width *= p
    # Store a guaranteed enclosing decimal interval, rounded outwards to 5 places.
    scale = 100000
    return [(lower*scale).__floor__()/scale, (upper*scale).__ceil__()/scale]


def exhaustive():
    cases = 0
    for p in (2,3,5):
        for d in (1,2,3):
            expected = unit_exponent(p,d)
            modulus = p**(expected+1)
            units = [i for i in range(1,modulus) if i%p]
            for coeff in product(range(modulus),repeat=d):
                def value(x):
                    v = 1
                    for c in reversed(coeff):
                        v = (v*x+c)%modulus
                    return v
                assert any(value(x)!=0 for x in units)
            # A degree-d monic attaining the claimed exponent at every unit.
            seq = [i for i in range(1, 2*d+3) if i%p][:d+1]
            assert all(prod(x-u for u in seq[:d])%p**expected==0 for x in units)
            assert prod(seq[d]-u for u in seq[:d])%modulus!=0
            cases += 1
    return cases


def margin_table():
    cases = json.loads((ROOT/"data/examples.json").read_text())
    panels = json.loads((ROOT/"data/unsigned.json").read_text())
    labels={str(c["label"]):int(c["p"]) for c in json.loads((ROOT/"checks/example_labels.json").read_text())}
    out = {}
    for case in cases:
        key, N = str(case["label"]), int(case["N"])
        hints = from_directions(N,panels[key])
        M = prod(x.modulus for x in hints)
        lo, hi = balanced_bounds(N)
        _, X = coordinate(lo,hi,2,1)
        p = labels[key]
        actual = prod(gcd(x.modulus, p*p+x.linear*p+x.constant) for x in hints)
        row={"guaranteed_for_eight_bits":damaged_bound(hints,8).bit_length(),
             "actual_agreement_bits":actual.bit_length(),
             "clean_full_channels":sum((p*p+h.linear*p+h.constant)%h.modulus==0 for h in hints)}
        for D in (7,12,20,32):
            # Public guarantee for any damaged positions including the largest moduli.
            E, params = -1, None
            for e in range(65):
                A = damaged_bound(hints,e)
                margin, s, t = best_parameters(N,M,lo,A,X,D)
                if margin<0:
                    break
                E, params = e, (s,t)
            if params:
                s,t=params
                assert guaranteed(N,M,lo,damaged_bound(hints,E),X,D,s,t)
            row[f"worst_errors_D{D}"]=E
        out[key]=row
    return out


if __name__=="__main__":
    results=dict(exhaustive=exhaustive(), budget={str(d):log_budget(d) for d in [2,16,128,2048,65536]},
                 agreement=margin_table())
    (ROOT/"checks/bounds.json").write_text(json.dumps(results,indent=2)+"\n")
    print(results,flush=True)
