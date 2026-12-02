#!/usr/bin/env python3
"""Generate a fixed synthetic benchmark below 2^32. By Dom the Developer.

This generator accepts no targets. Factors create synthetic products and
are written separately from the solver-input dataset.
"""
from pathlib import Path
from math import isqrt
import hashlib
import json

HERE = Path(__file__).resolve().parent
SEED = 2026120231
MAX_FACTOR = 65535
TRAIN_PER_WIDTH = 25
TEST_PER_WIDTH = 100


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dump(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True)+'\n')


def is_prime_trial(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n)+1, 2))


class HashRandom:
    """Version-independent SHA-256 counter sampling with rejection reduction."""
    def __init__(self, label):
        self.label = f'{SEED}|reverse-recovery-speed-v1|{label}|'.encode('ascii')
        self.counter = 0

    def below(self, bound):
        if not 0 < bound < 2**256:
            raise ValueError('Unsupported sampling bound')
        cutoff = 2**256-(2**256 % bound)
        while True:
            block = self.label+self.counter.to_bytes(8,'big')
            self.counter += 1
            value = int.from_bytes(hashlib.sha256(block).digest(),'big')
            if value < cutoff:
                return value % bound


def construct():
    prime_lists = {n:[p for p in range(2**(n-1),2**n) if is_prime_trial(p)]
                   for n in (*range(3,11),12,14,16)}
    inputs, answers, used = [], [], set()
    control_digest = hashlib.sha256()

    def add(case_id, role, p, q, factor_bits):
        p,q = max(p,q),min(p,q)
        N = p*q
        if N in used:
            raise ValueError('Duplicate product')
        used.add(N)
        inputs.append({'id':case_id,'role':role,'N':N,'product_bits':N.bit_length(),
                       'factor_bits':factor_bits})
        answers.append({'id':case_id,'p':p,'q':q})

    for n in range(3,11):
        primes = prime_lists[n]
        ordinal = 0
        for j,q in enumerate(primes):
            for p in primes[j+1:]:
                ordinal += 1
                add(f'control-n{n:02}-{ordinal:04}','control',p,q,n)
                control_digest.update(f'{p*q},{p},{q}\n'.encode('ascii'))

    for width in (24,28,32):
        primes = prime_lists[width//2]
        for role,size in (('train',TRAIN_PER_WIDTH),('test',TEST_PER_WIDTH)):
            rng = HashRandom(f'{role}|product-bits={width}')
            ordinal = 0
            while ordinal < size:
                i = rng.below(len(primes))
                j = rng.below(len(primes)-1)
                if j >= i:
                    j += 1
                p,q = primes[i],primes[j]
                N = p*q
                if N.bit_length() != width or N in used:
                    continue
                ordinal += 1
                add(f'{role}-w{width:02}-{ordinal:03}',role,p,q,width//2)

    dataset = {
        'schema':'reverse-recovery-synthetic-v1','public_byline':'Dom the Developer',
        'seed':SEED,'sampler':'SHA-256 counter v1; rejection-reduced indices; separate role/width streams',
        'generator_sha256':sha(Path(__file__)),
        'solver_argument':'N only; case identifiers, role, sizes, and expected factors are not solver arguments',
        'promise':'N is the product of two distinct odd primes with equal factor bit length',
        'limits':{'maximum_product_bits':32,'maximum_factor':MAX_FACTOR},
        'partitions':{
            'control':'Complete same-width distinct odd-prime pairs, factor bits 3 through 10; development controls',
            'train':'25 fresh exact-width products per width 24, 28, 32; tuning only',
            'test':'100 fresh exact-width products per width 24, 28, 32; held-out final evaluation'},
        'sampling_rule':'Draw two distinct primes from the indicated factor-bit interval; reject duplicate products or products outside the exact requested bit width. Selection uses no solver outcome.',
        'complete_control_input_factor_digest':control_digest.hexdigest(),
        'cases':inputs}
    return dataset,answers


def main():
    dataset,answers = construct()
    dataset_path = HERE/'dataset.json'
    dump(dataset_path,dataset)
    dump(HERE/'expected.json',{
        'schema':'reverse-recovery-expected-v1','public_byline':'Dom the Developer',
        'dataset_sha256':sha(dataset_path),
        'use':'Verification and generation provenance only. Never supplied to a solver.',
        'answers':answers})
    largest = max(dataset['cases'],key=lambda c:c['N'])
    print(json.dumps({'cases':len(answers),'largest_actual_N':largest['N'],
                      'largest_actual_bit_length':largest['product_bits'],
                      'largest_case_id':largest['id'],'dataset_sha256':sha(dataset_path)},indent=2))


if __name__ == '__main__':
    main()
