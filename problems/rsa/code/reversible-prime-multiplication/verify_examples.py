#!/usr/bin/env python3
"""Check delivered finite circuits using only Python's standard library."""
import json
from pathlib import Path
from nct_common import compile_gates, run_compiled, verify
from fixed_factor_families import Q3_LOCAL, Q3_MAP

def main():
    root=Path(__file__).resolve().parents[2]/'artifacts'/'reversible-prime-multiplication'
    data=json.loads((root/'small-circuits.json').read_text())
    for entry in data['circuits']:
        checked=verify(entry['k'],entry['gates'])
        assert checked==entry['verification']
        print(f"k={entry['k']}: {checked['gate_count']} gates, "
              f"{checked['valid_pair_count']} prime pairs, "
              f"{checked['states']} states: PASS")
    actual=tuple(run_compiled(x,compile_gates(Q3_LOCAL)) for x in range(8))
    assert actual==Q3_MAP
    print('Fixed-q3 local seven-gate permutation: PASS')

if __name__=='__main__':
    main()
