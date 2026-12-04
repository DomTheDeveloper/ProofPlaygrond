"""Run both complete solvers separately on the original 72-bit block-sieve fixture."""
import argparse
import json
import resource
from math import gcd
from time import perf_counter

N = 3168138414521164122221


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('method', choices=('fifth','fourth'))
    args = parser.parse_args()
    if args.method == 'fifth':
        from generator_preprocess import generate as solve
    else:
        from block_sieve import factor_block as solve
    start = perf_counter()
    result = solve(N)
    elapsed = perf_counter() - start
    expected = [55991841533,56582143537]
    if sorted((result['factor'],result['cofactor'])) != expected or N != expected[0]*expected[1]:
        raise AssertionError(result)
    witness = result['residue'] if args.method == 'fifth' else result['witness']
    if gcd(witness,N) != result['factor']:
        raise AssertionError('invalid witness')
    print(json.dumps(dict(method=args.method,N=N,seconds=elapsed,
                          peak_kib_linux=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                          result=result),indent=2))

if __name__ == '__main__':
    main()
