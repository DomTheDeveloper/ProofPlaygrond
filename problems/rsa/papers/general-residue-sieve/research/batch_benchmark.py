"""Replay equal signed order-residue streams with one-sided and strict decoders."""
import argparse
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt
from pathlib import Path
from statistics import median
from time import perf_counter

from batch_sieve import split_stream, product_tree

try:
    from flint import fmpz
except ImportError:
    fmpz = int

ROOT = Path(__file__).resolve().parent


def primes(limit):
    cand = bytearray(b'\1' * (limit+1))
    cand[:2] = b'\0\0'
    for p in range(2, isqrt(limit)+1):
        if cand[p]:
            cand[p*p::p] = bytes((limit-p*p)//p+1)
    return [i for i in range(2, limit+1) if cand[i]]


def layer(n, base, exponents):
    previous, value, gaps = 0, fmpz(1), {}
    for exponent in exponents:
        gap = exponent - previous
        if gap not in gaps:
            gaps[gap] = pow(base, gap, n)
        value = value * gaps[gap] % n
        yield (value-1) % n
        previous = exponent


def capture(result):
    return None if not result['factors'] else {
        'factors': [hex(p) for p in result['factors']],
        'route': result['route'], 'witness': hex(result['witness']),
        'other': hex(result['other']) if result['other'] is not None else None,
        'retained': result['retained']}


def compare(n, expected, bases, exponents, repeats):
    mod = fmpz(n)
    times = []
    for _ in range(repeats):
        start = perf_counter()
        roots, singles = [], []
        for base in bases:
            result = split_stream(mod, layer(mod, base, exponents))
            if result['factors']:
                assert result['factors'] == expected
                singles.append([base, result['route']])
            if result['route'] != 'saturation':
                roots.append(result['witness'] or 1)
        # If no individual layer saturates, block products with gcd=1 may be
        # replaced by 1 for the cross-layer comparison. Their unit scalings
        # cannot affect the hit criterion. The online measurements below use
        # the original full term stream, with no such replacement.
        cross = split_stream(mod, roots)
        pooled_strict = any(r == 'saturation' for _, r in singles) or cross['route'] == 'saturation'
        times.append(perf_counter()-start)
    begin = perf_counter()
    terms = (r for base in bases for r in layer(mod, base, exponents))
    one_gcd = split_stream(mod, terms)
    elapsed = perf_counter() - begin
    assert bool(one_gcd['factors']) == bool(singles)
    assert (one_gcd['route'] == 'saturation') == pooled_strict
    if singles:
        assert one_gcd['factors'] == expected
    return {'bits': n.bit_length(), 'individual_one_sided': len(singles),
            'individual_strict': sum(r == 'saturation' for _,r in singles),
            'proper_layers': singles, 'pooled_strict': pooled_strict,
            'pooled_one_sided': bool(singles), 'pooled_witness': capture(one_gcd),
            'retained_until_stop': one_gcd['retained'], 'pooled_seconds': elapsed,
            'all_layers_median_seconds': median(times)}


def verify_small():
    cases = hits = witnesses = 0
    for p,q in [(2,3),(3,5),(5,7),(7,11)]:
        n = p*q
        alphabet = [0,1,n,-p,-q,p,q,n+1]
        for m in range(5):
            for values in product(alphabet,repeat=m):
                indices = [i for i,x in enumerate(values) if 1<gcd(x,n)<n]
                direct = split_stream(n,values)
                first = product_tree(n,values)
                all_hits = product_tree(n,values,True)
                assert all_hits['leaves'] == indices
                assert all_hits['factors'] == first['factors'] == direct['factors'] == ([p,q] if indices else None)
                assert not indices or first['leaves'][0] in indices
                cases += 1
                hits += bool(indices)
                witnesses += len(indices)
    return {'streams': cases, 'hit_streams': hits, 'recoverable_occurrences': witnesses,
            'alphabet': '0,1,N,-p,-q,p,q,N+1, with repetitions where applicable',
            'lengths': '0 through 4'}


def main():
    par = argparse.ArgumentParser(description=__doc__)
    par.add_argument('--input',type=Path,default=ROOT/'batch_inputs.json')
    par.add_argument('--output',type=Path,default=ROOT/'batch_results.json')
    par.add_argument('--repeats',type=int,default=3)
    args=par.parse_args()
    data=json.loads(args.input.read_text())
    exponents=primes(512); bases=tuple(range(2,65))
    rows=[]
    for item in data:
        n=int(item['N_hex'],16)
        pair=sorted(int(x,16) for x in item['labels'])
        assert pair[0]*pair[1] == n
        result=compare(n,pair,bases,exponents,args.repeats if item['group'] in ('large_controls','constructed_balanced') else 1)
        rows.append({'group': item['group'], 'rep': item['rep'], **result})
    summary={}
    for group in dict.fromkeys(row['group'] for row in rows):
        selected=[r for r in rows if r['group']==group]
        summary[group]={'inputs':len(selected), 'one_sided_hits':sum(r['pooled_one_sided'] for r in selected),
            'strict_hits':sum(r['pooled_strict'] for r in selected),
            'individual_one_sided_total':sum(r['individual_one_sided'] for r in selected),
            'individual_strict_total':sum(r['individual_strict'] for r in selected)}
    result={'arithmetic': 'python-flint' if fmpz is not int else 'Python integers',
            'input_sha256':sha256(args.input.read_bytes()).hexdigest(), 'base_range':[2,64],
            'prime_exponent_limit':512, 'exponents_per_layer':len(exponents),
            'base_layers_per_input':len(bases), 'frozen_repeats':args.repeats,
            'small_test':verify_small(),'summary':summary,'rows':rows}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({**summary,'small_test':result['small_test']},indent=2))


if __name__=='__main__':
    main()
