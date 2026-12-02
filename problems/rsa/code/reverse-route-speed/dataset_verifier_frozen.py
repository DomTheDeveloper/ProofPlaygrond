#!/usr/bin/env python3
"""Independently validate the fixed synthetic dataset. By Dom the Developer.

Uses an Eratosthenes sieve, independently of the generator's trial-primality
routine. Does not call a factor-recovery solver and accepts no target CLI.
"""
from collections import Counter
from math import isqrt
from pathlib import Path
import hashlib
import json
import platform

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_dataset(dataset_path, expected_path):
    dataset = json.loads(dataset_path.read_text())
    expected = json.loads(expected_path.read_text())
    require(dataset['schema'] == 'reverse-recovery-synthetic-v1', 'Wrong input schema')
    require(expected['schema'] == 'reverse-recovery-expected-v1', 'Wrong answer schema')
    require(expected['dataset_sha256'] == sha(dataset_path), 'Answer file belongs to different inputs')
    rows, answers = dataset['cases'], expected['answers']
    require(len(rows) == len(answers) == 4417, 'Wrong total case count')
    require(len({r['id'] for r in rows}) == len(rows), 'Duplicate case identifiers')
    require(len({r['N'] for r in rows}) == len(rows), 'Repeated product across partitions')
    answer_map = {r['id']:r for r in answers}
    require(len(answer_map) == len(answers), 'Duplicate answer identifiers')
    require(set(answer_map) == {r['id'] for r in rows}, 'Answer coverage mismatch')

    sieve = bytearray(b'\1')*65536
    sieve[:2] = b'\0\0'
    for d in range(2,isqrt(65535)+1):
        if sieve[d]:
            sieve[d*d::d] = b'\0'*((65535-d*d)//d+1)
    counts = Counter()
    seen_control = set()
    digest = hashlib.sha256()
    for r in rows:
        require(set(r) == {'id','role','N','product_bits','factor_bits'}, 'Unexpected solver-input fields')
        answer = answer_map[r['id']]
        require(set(answer) == {'id','p','q'}, 'Unexpected answer fields')
        N,n,p,q = r['N'],r['factor_bits'],answer['p'],answer['q']
        require(all(type(x) is int for x in (N,n,p,q)), 'Noninteger data')
        require(3 <= q < p <= 65535 and p%2 == q%2 == 1, 'Wrong factor ordering or range')
        require(sieve[p] and sieve[q], 'A generating factor is not prime')
        require(p*q == N and 0 < N < 2**32, 'Product mismatch or cap exceeded')
        require(p.bit_length() == q.bit_length() == n, 'Unequal factor bit lengths')
        require(N.bit_length() == r['product_bits'] and (N.bit_length()+1)//2 == n,
                'Incorrect product or factor-width metadata')
        if r['role'] == 'control':
            require(3 <= n <= 10, 'Control factor width outside promise')
            counts[('control',n)] += 1
            seen_control.add((n,p,q))
            digest.update(f'{N},{p},{q}\n'.encode('ascii'))
        else:
            require(r['role'] in ('train','test') and r['product_bits'] in (24,28,32),
                    'Unexpected sampled partition')
            require(r['product_bits'] == 2*n, 'Sample product is not exactly the requested width')
            counts[(r['role'],r['product_bits'])] += 1

    complete = set()
    for n in range(3,11):
        primes = [p for p in range(2**(n-1),2**n) if sieve[p]]
        complete.update((n,p,q) for j,q in enumerate(primes) for p in primes[j+1:])
    require(seen_control == complete and len(complete) == 4042, 'Small domain is not complete')
    require(digest.hexdigest() == dataset['complete_control_input_factor_digest'] ==
            '0d4271b55f57a639fb78ecb4bcf022dd8cdad4b883d664fe06670635fec2b899',
            'Original complete-control digest changed')
    for width in (24,28,32):
        require(counts[('train',width)] == 25 and counts[('test',width)] == 100,
                'Wrong train/test sample counts')
    groups = []
    for role,width in sorted(counts):
        subset = [r for r in rows if r['role'] == role and
                  (r['factor_bits'] if role == 'control' else r['product_bits']) == width]
        largest = max(subset,key=lambda r:r['N'])
        groups.append({'role':role,'group_width_kind':'factor_bits' if role == 'control' else 'product_bits',
                       'group_width':width,'cases':len(subset),'minimum_N':min(r['N'] for r in subset),
                       'maximum_N':largest['N'],'maximum_case_id':largest['id'],
                       'actual_product_bits_min':min(r['product_bits'] for r in subset),
                       'actual_product_bits_max':max(r['product_bits'] for r in subset)})
    largest = max(rows,key=lambda r:r['N'])
    return {'public_byline':'Dom the Developer','all_verified':True,'cases':len(rows),
            'complete_small_cases':4042,'training_cases':75,'held_out_test_cases':300,
            'seed':dataset['seed'],'dataset_sha256':sha(dataset_path),'expected_sha256':sha(expected_path),
            'largest_actual_N':largest['N'],'largest_actual_bit_length':largest['product_bits'],
            'largest_case_id':largest['id'],'partitions_product_disjoint':True,
            'primality_check':'Independent Eratosthenes sieve through 65535',
            'original_control_digest':digest.hexdigest(),'groups':groups,
            'solver_runs':0,'timing_status':'No recovery solver or baseline has been run by this verifier.'}


def main():
    dataset_path,expected_path = HERE/'dataset.json',HERE/'expected.json'
    data = json.loads(dataset_path.read_text())
    require(sha(HERE/'generate_dataset.py') == data['generator_sha256'], 'Generator source hash changed')
    report = verify_dataset(dataset_path,expected_path)
    report.update({'generator_sha256':data['generator_sha256'],
                   'verifier_sha256':sha(Path(__file__)),
                   'python':platform.python_version(),'machine':platform.machine()})
    (HERE/'dataset-verification.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:report[k] for k in ('all_verified','cases','complete_small_cases',
          'training_cases','held_out_test_cases','largest_actual_N','largest_actual_bit_length','solver_runs')},indent=2))


if __name__ == '__main__':
    main()
