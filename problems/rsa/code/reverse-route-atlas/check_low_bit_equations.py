#!/usr/bin/env python3
"""Exhaustive bounded audit of modular partner equations, not factor recovery."""
from collections import Counter
from pathlib import Path
import json


def bit(word, i):
    return word >> i & 1


def anf_coefficients(values):
    out = values.copy()
    width = (len(out) - 1).bit_length()
    for i in range(width):
        for mask in range(len(out)):
            if mask >> i & 1:
                out[mask] ^= out[mask ^ (1 << i)]
    return out


def run():
    degree_rows, checked = [], 0
    for k in range(3, 9):
        modulus = 1 << k
        by_N = []
        for N in range(1, modulus, 2):
            values = [N * pow(1 + 2 * u, -1, modulus) % modulus
                      for u in range(1 << (k - 1))]
            for u, q in enumerate(values):
                p = 1 + 2 * u
                assert bit(q, 1) == bit(N, 1) ^ bit(p, 1)
                assert bit(q, 2) == bit(N, 2) ^ bit(p, 2)
                gamma = 1 ^ bit(N, 1) ^ bit(N, 2)
                if k >= 4:
                    assert bit(q, 3) == bit(N, 3) ^ bit(p, 3) ^ (gamma & (bit(p, 1) ^ bit(p, 2)))
                if k >= 5:
                    n1, n2, n3 = (bit(N, i) for i in (1, 2, 3))
                    p1, p2, p3 = (bit(p, i) for i in (1, 2, 3))
                    a1 = n2 ^ (n1 & n2) ^ (n1 & n3) ^ (n2 & n3)
                    a2 = (n1 & n2) ^ n3 ^ (n1 & n3) ^ (n2 & n3)
                    a3 = 1 ^ n1 ^ n3
                    expected = bit(N, 4) ^ bit(p, 4) ^ (a1 & p1) ^ (a2 & p2) ^ (a3 & p3)
                    expected ^= gamma & ((p1 & p2) ^ (p1 & p3) ^ (p2 & p3))
                    assert bit(q, 4) == expected
                assert N * pow(q, -1, modulus) % modulus == p
                checked += 1
            coefficients = anf_coefficients(values)
            degrees = [max(mask.bit_count() for mask, word in enumerate(coefficients)
                           if word >> i & 1) for i in range(1, k)]
            by_N.append(dict(N=N, degrees=degrees))
        histogram = Counter(tuple(row['degrees']) for row in by_N)
        degree_rows.append(dict(k=k, by_N=by_N,
                                degree_vector_counts=[dict(degrees=list(d), count=c)
                                                      for d, c in sorted(histogram.items())],
                                affine_N=[row['N'] for row in by_N if max(row['degrees']) <= 1]))
    return dict(operand_residue_pairs_checked=checked,
                scope='all odd N and p residues modulo 2^k, k=3..8',
                first_four_bit_equations_verified=True,
                fifth_bit_equation_verified=True,
                partner_involution_verified=True,
                widths=degree_rows,
                caveat='p is a free residue parameter. These equations do not select an integer factor.')


if __name__ == '__main__':
    result = run()
    (Path(__file__).resolve().parents[2] / 'artifacts' / 'reverse-route-atlas' / 'low_bit_equations.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'widths'}, indent=2))
    for row in result['widths']:
        print(json.dumps({k:v for k,v in row.items() if k != 'by_N'}))
