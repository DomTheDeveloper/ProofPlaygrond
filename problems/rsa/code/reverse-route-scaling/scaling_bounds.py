#!/usr/bin/env python3
"""Integer table-size bounds; no factor search or recovery is performed."""
from pathlib import Path
import hashlib
import json


def small_prime_count(n):
    """Elementary sieve used only up to n=16 to check small exact counts."""
    assert 2 <= n <= 16
    bound = 1 << n
    flags = bytearray(b'\x01') * bound
    flags[:2] = b'\x00\x00'
    for p in range(2, int(bound**0.5) + 1):
        if flags[p]:
            for multiple in range(p*p, bound, p):
                flags[multiple] = 0
    return sum(flags)


def main():
    rows = []
    for k in range(2, 14):
        w = 1 << k
        n = w // 2
        row = dict(word_bits=w, factor_cap_bits=n,
                   newton_updates_from_one_bit=k)
        if n <= 16:
            count = small_prime_count(n)
            row.update(exact_prime_count=count,
                       exact_pair_count=count*(count-1)//2)
        if n >= 5:
            r = (10 * (1 << n)) // (7*n)
            lower = r*(r+1)//2
            exponent = lower.bit_length()-1
            assert lower >= 1 << exponent
            row.update(pair_lower_bound=str(lower),
                       pair_lower_bound_at_least_power_of_two=exponent)
        rows.append(row)
    assert [x['exact_pair_count'] for x in rows if 'exact_pair_count' in x] == [1,15,1431,21395611]
    assert rows[-1]['pair_lower_bound_at_least_power_of_two'] == 8168
    result = dict(
        meaning='Existing promise: every pair of distinct primes 2<=q<p<2^(w/2).',
        formula='R=floor(10*2^n/(7n)); K>=R(R+1)/2 for n>=5.',
        theorem_input='Rosser-Schoenfeld (1962), Corollary 1 (3.5): pi(x)>x/log(x) for x>=17; log(2)<7/10.',
        scope='Explicit all-pair table entry lower bound, not a general factoring or compact-program lower bound.',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        rows=rows)
    output = Path(__file__).resolve().parents[2] / 'artifacts/reverse-route-scaling/scaling/scaling_bounds.json'
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps([{key:value for key,value in row.items()
                       if key!='pair_lower_bound'} for row in rows], indent=2))


if __name__ == '__main__':
    main()
