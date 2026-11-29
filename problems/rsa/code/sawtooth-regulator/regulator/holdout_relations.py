"""Fixed-budget 80-bit holdout for the smooth relation evaluator."""
from random import Random
from time import perf_counter
from sympy import isprime
from unit_relation import regulator_multiple, verify_relation


def prime_with_residue(random, residue):
    while True:
        top = random.randrange(3 << 35, 1 << 37)
        candidate = (top << 3) + residue
        if isprime(candidate):
            return candidate


def main():
    random = Random(20261128)
    successes = 0
    first_splits = 0
    for index in range(8):
        p = prime_with_residue(random, 7)
        q = prime_with_residue(random, 5)
        n = p*q
        assert n.bit_length() == 80
        start = perf_counter()
        result = regulator_multiple(n, 6500, 2000000)
        seconds = perf_counter() - start
        if result is None:
            print(index+1, n, 'no relation', round(seconds,3), flush=True)
            continue
        distance, relation = result
        successes += 1
        factor = verify_relation(n, relation, 6500)
        assert factor in (None,p,q)
        first_splits += int(factor is not None)
        print(index+1, n, 'positive multiple',len(relation),'terms;',round(seconds,3),'seconds;',
              'first-relation gcd =',factor,flush=True)
    print('Positive mR:', successes,'of 8;', 'first-relation proper gcds:',first_splits)


if __name__ == '__main__':
    main()
