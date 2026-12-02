#!/usr/bin/env python3
"""Exact finite ANF fitting and held-out tests on toy semiprimes.

Hard bounded to operand widths <= 8 (products < 2^16).
This program studies interpolation on already enumerated small prime pairs.
It is not a general or scalable factor-recovery algorithm.

An output word coefficient packs the GF(2) coefficients of all q output bits.
The same monomial basis is used for each bit; solving with word-valued RHS
is exactly solving the independent Boolean linear systems simultaneously.
"""
from itertools import combinations
from math import isqrt
from random import Random
from pathlib import Path
import json
import time

MAX_WIDTH = 8
MAX_DEGREE = 6
SEED = 20261202


def cases_for(n):
    assert 3 <= n <= MAX_WIDTH
    primes = [p for p in range(2, 1 << n)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    return sorted(({'N': p*q, 'p': p, 'q': q}
                   for q,p in combinations(primes, 2)), key=lambda r:r['N'])


def monomial_basis(width, degree):
    return [sum(1 << i for i in sub)
            for k in range(degree+1)
            for sub in combinations(range(width), k)]


def feature_row(N, width, degree, indices):
    ones = [i for i in range(width) if N >> i & 1]
    row = 0
    for k in range(min(degree, len(ones))+1):
        for sub in combinations(ones, k):
            monomial = sum(1 << i for i in sub)
            row |= 1 << indices[monomial]
    return row


def solve_at_degree(cases, width, degree):
    basis = monomial_basis(width, degree)
    indices = {mask:i for i,mask in enumerate(basis)}
    rows = [feature_row(c['N'], width, degree, indices) for c in cases]
    pivots = {}
    for i, (initial, case) in enumerate(zip(rows, cases)):
        row, rhs, witness = initial, case['q'], 1 << i
        while row:
            pivot = row.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = (row, rhs, witness)
                break
            other_row, other_rhs, other_witness = pivots[pivot]
            row ^= other_row
            rhs ^= other_rhs
            witness ^= other_witness
        if row == 0 and rhs:
            chosen = [j for j in range(len(cases)) if witness >> j & 1]
            check_row, check_rhs = 0, 0
            for j in chosen:
                check_row ^= rows[j]
                check_rhs ^= cases[j]['q']
            assert check_row == 0 and check_rhs == rhs and rhs != 0
            return {
                'degree':degree, 'basis_monomials':len(basis),
                'consistent':False, 'rows_examined':i+1,
                'rank_before_first_inconsistency':len(pivots),
                'certificate_case_indices':chosen,
                'certificate_xor_output_word':rhs,
                'certificate_verified':True,
            }
    coefficients = [0] * len(basis)
    # Each pivot is its row's highest bit. Solve in increasing pivot order.
    for pivot in sorted(pivots):
        row, rhs, _ = pivots[pivot]
        lower = row ^ (1 << pivot)
        while lower:
            least = lower & -lower
            rhs ^= coefficients[least.bit_length()-1]
            lower ^= least
        coefficients[pivot] = rhs
    sparse = [[mask, word] for mask, word in zip(basis, coefficients) if word]
    for c in cases:
        assert predict(c['N'], sparse) == c['q']
    return {
        'degree':degree, 'basis_monomials':len(basis),
        'consistent':True, 'matrix_rank':len(pivots),
        'nonzero_word_monomials':len(sparse),
        'nonzero_bit_monomials':sum(word.bit_count() for _,word in sparse),
        'coefficients':sparse,
        'all_training_cases_verified':True,
    }


def predict(N, coefficients):
    answer = 0
    for mask, word in coefficients:
        if N & mask == mask:
            answer ^= word
    return answer


def fit_minimum(cases, width):
    attempts = []
    for degree in range(MAX_DEGREE+1):
        result = solve_at_degree(cases, width, degree)
        attempts.append(result)
        if result['consistent']:
            return {'minimum_degree':degree,
                    'lower_degree_inconsistency_certificates':attempts[:-1],
                    'fit':result}
    return {'minimum_degree':None,
            'tested_degrees_through':MAX_DEGREE,
            'inconsistency_certificates':attempts}


def run_width(n):
    cases = cases_for(n)
    start = time.perf_counter()
    complete = fit_minimum(cases, 2*n)
    result = {'operand_width':n, 'product_bits':2*n,
              'case_count':len(cases), 'cases':cases,
              'full_domain_fit':complete,
              'full_fit_seconds':time.perf_counter()-start}
    if n >= 5:
        order = list(range(len(cases)))
        Random(SEED+n).shuffle(order)
        count = (4*len(order))//5
        train_indices = sorted(order[:count])
        heldout_indices = sorted(order[count:])
        train = [cases[i] for i in train_indices]
        fitted = fit_minimum(train, 2*n)
        tests = []
        if fitted['minimum_degree'] is not None:
            coefficients = fitted['fit']['coefficients']
            for i in heldout_indices:
                c = cases[i]
                value = predict(c['N'], coefficients)
                tests.append({**c, 'predicted_q':value,
                              'correct':value == c['q']})
        odd = [c for c in tests if c['N'] % 2]
        even = [c for c in tests if not c['N'] % 2]
        result['holdout'] = {
            'split_seed':SEED+n,
            'train_case_indices':train_indices,
            'heldout_case_indices':heldout_indices,
            'train_count':len(train_indices), 'heldout_count':len(heldout_indices),
            'fit':fitted,
            'correct':sum(t['correct'] for t in tests),
            'accuracy':sum(t['correct'] for t in tests)/len(tests) if tests else None,
            'odd_cases':len(odd), 'odd_correct':sum(t['correct'] for t in odd),
            'even_cases':len(even), 'even_correct':sum(t['correct'] for t in even),
            'tests':tests,
            'postprocessing':'none; exact raw polynomial output compared with q',
        }
    return result


def brief(result):
    out = []
    for row in result['widths']:
        fit = row['full_domain_fit']
        small = {'n':row['operand_width'], 'pairs':row['case_count'],
                 'minimum_full_degree':fit['minimum_degree'],
                 'seconds':round(row['full_fit_seconds'],3)}
        if fit['minimum_degree'] is not None:
            small['word_monomials'] = fit['fit']['nonzero_word_monomials']
            small['bit_monomials'] = fit['fit']['nonzero_bit_monomials']
        if 'holdout' in row:
            h = row['holdout']
            small['holdout_train_degree'] = h['fit']['minimum_degree']
            small['holdout_correct'] = h['correct']
            small['holdout_count'] = h['heldout_count']
            small['holdout_odd_correct'] = h['odd_correct']
            small['holdout_odd_count'] = h['odd_cases']
        out.append(small)
    return out


if __name__ == '__main__':
    result = {
        'model':'Boolean ANF over GF(2), independent output bits packed into q',
        'max_operand_width':MAX_WIDTH, 'max_degree':MAX_DEGREE,
        'domain':'all primes p>q below 2^n; includes q=2',
        'nonpromise_inputs':'unconstrained; no claimed behavior',
        'coefficient_selection':'highest-index pivot; free coefficients set to zero',
        'widths':[run_width(n) for n in range(3,MAX_WIDTH+1)],
        'limits':[
            'Finite exact interpolation is not an all-width factor algorithm.',
            'Minimum degree is proved only for each specified finite domain.',
            'Heldout evaluation does not include any arithmetic correction or search.',
            'Coefficient construction enumerates known toy prime pairs.',
        ]}
    output = (Path(__file__).resolve().parents[2] / 'artifacts' / 'reverse-route-atlas' / 'anf_audit' / 'anf_results.json')
    output.write_text(json.dumps(result,indent=2)+'\n')
    summary = brief(result)
    (Path(__file__).resolve().parents[2] / 'artifacts' / 'reverse-route-atlas' / 'anf_audit' / 'anf_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))
