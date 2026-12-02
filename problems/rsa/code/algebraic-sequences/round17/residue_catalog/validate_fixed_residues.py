#!/usr/bin/env python3
"""Fixed finite residue-class verification. By Dom the Developer.

The only domains are odd residues modulo 2,4,...,256. This checks an
algebraic classification; it accepts no products, moduli, or target inputs.
"""
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
RSA_ROOT = ROOT.parents[3]
RESULT_DIR = RSA_ROOT / 'artifacts' / 'algebraic-sequences' / 'round17' / 'residue_catalog'
EXPECTED_UNIQUE = {
    1: [1], 2: [1, 3], 3: [1, 3, 5, 7],
    4: [3, 5, 11, 13], 5: [3, 13, 19, 29],
    6: [], 7: [], 8: [],
}


def main():
    if len(sys.argv) != 1:
        raise SystemExit('This fixed residue fixture accepts no arguments.')
    rows, witnesses64 = [], []
    total_pairs = 0
    for k in range(1, 9):
        modulus = 1 << k
        buckets = {r: {} for r in range(1, modulus, 2)}
        for u in range(1, modulus, 2):
            for v in range(1, modulus, 2):
                r, h = (u * v) % modulus, u ^ v
                buckets[r].setdefault(h, [u, v])
                total_pairs += 1
        unique = [r for r, values in buckets.items() if len(values) == 1]
        assert unique == EXPECTED_UNIQUE[k]
        assert all(next(iter(buckets[r])) == r - 1 for r in unique)
        if k == 6:
            for r, values in buckets.items():
                h1, h2 = sorted(values)[:2]
                witnesses64.append({'product_residue': r,
                                    'first': {'operands': values[h1], 'xor': h1},
                                    'second': {'operands': values[h2], 'xor': h2}})
        rows.append({'bits': k, 'modulus': modulus,
                     'ordered_odd_operand_pairs': (modulus // 2) ** 2,
                     'unique_xor_product_residues': unique,
                     'xor_values_by_product_residue':
                         {str(r): sorted(values) for r, values in buckets.items()}})
    descriptors = {}
    for r in range(1, 32, 2):
        k = 5 if r % 16 in (3, 13) else 4 if r % 8 in (3, 5) else 3
        key = f'{k}:{(r % (1 << k)) - 1}'
        descriptors.setdefault(key, []).append(r)
    assert len(descriptors) == 8
    assert total_pairs == 21845 and len(witnesses64) == 32
    result = {'byline': 'Dom the Developer', 'passed': True,
              'scope': 'Exhaustive odd residue pairs for eight fixed tiny moduli; no factor recovery.',
              'maximum_modulus': 256, 'ordered_pairs_checked': total_pairs,
              'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
              'classification': rows,
              'mod64_ambiguity_witnesses': witnesses64,
              'strongest_guaranteed_descriptor_classes_mod32': descriptors,
              'general_lifting_argument': 'Written proof required for all k >= 6; finite checks alone are not that proof.'}
    RESULT_DIR.mkdir(parents=True, exist_ok=True)
    (RESULT_DIR / 'results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'passed': True, 'ordered_pairs_checked': total_pairs,
                      'unique_xor_product_residues': EXPECTED_UNIQUE,
                      'mod64_ambiguity_witness_count': len(witnesses64),
                      'descriptor_class_count': len(descriptors)}, indent=2))


if __name__ == '__main__':
    main()
