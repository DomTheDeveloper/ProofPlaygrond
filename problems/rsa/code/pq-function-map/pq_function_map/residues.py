"""Exact partial observations of the sum and gap from N modulo 24."""
from collections import Counter
from math import floor, gcd

from .data import write_rows

MODULUS = 24
UNITS = tuple(r for r in range(MODULUS) if gcd(r, MODULUS) == 1)


def sum_residues(n):
    common = gcd(n + 1, MODULUS)
    return tuple(r for r in range(MODULUS) if gcd(r, MODULUS) == common)


def project_sum(estimate, n):
    candidates = (r + MODULUS*floor((estimate-r)/MODULUS + .5) for r in sum_residues(n))
    return min(candidates, key=lambda value: (abs(value-estimate), -value))


def verify_residues(pairs, out):
    count = Counter()
    for p, q in pairs:
        n = p*q
        assert gcd(p+q, MODULUS) == gcd(n+1, MODULUS)
        assert gcd(p-q, MODULUS) == gcd(n-1, MODULUS)
        count[n%MODULUS] += 1
    rows = []
    for n in UNITS:
        possible = sorted({(a+b)%MODULUS for a in UNITS for b in UNITS if a*b%MODULUS == n})
        assert tuple(possible) == sum_residues(n)
        rows.append(dict(product_mod_24=n, sum_gcd_24=gcd(n+1, MODULUS), gap_gcd_24=gcd(n-1, MODULUS),
                         possible_sum_residues=" ".join(map(str, possible)), study_pairs=count[n]))
    write_rows(out/"public-residues.csv", rows)
