#!/usr/bin/env python3
"""Fixed elementary identity and row-census checks. Dom the Developer.

Only five tiny products are used. There is no arbitrary-target interface,
larger-input experiment, or scalable recovery workflow. Prior experiment
records are read only after the current outputs have been computed and
validated, solely for a count/output comparison.
"""
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import platform
import sys
from time import get_clock_info, perf_counter


ROOT = Path(__file__).resolve().parent
RSA_ROOT = ROOT.parents[3]
RESULT_DIR = RSA_ROOT / 'artifacts' / 'algebraic-sequences' / 'round15' / 'experiment'
TARGETS = (35, 143, 551, 2867, 899)
MAX_N = 2867
MAX_OPERAND_BITS = 6


def require(condition, message):
    if not condition:
        raise ValueError(message)


def tiny_prime(value):
    require(type(value) is int and 0 <= value <= 63, 'Primality scope is 0..63.')
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


def main():
    RESULT_DIR.mkdir(parents=True, exist_ok=True)
    require(len(sys.argv) == 1, 'This fixed experiment accepts no arguments.')
    require(TARGETS == (35, 143, 551, 2867, 899)
            and MAX_N == 2867 and MAX_OPERAND_BITS == 6, 'Fixed scope changed.')
    started_all = perf_counter()
    cases = []
    for n in TARGETS:
        require(1 < n <= MAX_N and n.bit_length() % 2 == 0, 'Unexpected target.')
        b, m = n.bit_length() // 2, isqrt(n)
        require(3 <= b <= MAX_OPERAND_BITS, 'Operand-width cap exceeded.')

        started = perf_counter()
        a_values, indicators, prefix_product = [1], [], 1
        # A_1 is the empty product. Every d=2..M is evaluated, even after A=0.
        for d in range(2, m + 1):
            exponent = n % d
            coefficient = int(exponent == 0)
            upper, lower = n // d, (n - 1) // d
            floor_difference = upper - lower
            require(coefficient in (0, 1) and coefficient == floor_difference,
                    'Coefficient and floor expressions disagree.')
            prefix_product *= 1 - coefficient
            a_values.append(prefix_product)
            indicators.append({'d': d, 'remainder_exponent': exponent,
                               'coefficient_of_X0': coefficient,
                               'floor_N_over_d': upper,
                               'floor_N_minus_1_over_d': lower,
                               'floor_difference': floor_difference,
                               'A_d': prefix_product})
        q = 1 + sum(a_values)
        require(n % q == 0, 'Sequence did not produce a divisor.')
        p = n // q
        require(p > q and p * q == n and tiny_prime(p) and tiny_prime(q),
                'Sequence result failed prime/product/order validation.')
        require(p.bit_length() == q.bit_length() == b, 'Sequence factor widths differ.')
        transitions = [k for k in range(2, m + 1) if a_values[k - 2] != a_values[k - 1]]
        coefficient_ones = [row['d'] for row in indicators if row['coefficient_of_X0']]
        require(len(a_values) == m and transitions == [q] and coefficient_ones == [q],
                'Unexpected transition or divisor-indicator population.')
        require(a_values == [1] * (q - 1) + [0] * (m - q + 1),
                'The exact run-length formula failed.')
        sequence_seconds = perf_counter() - started

        started = perf_counter()
        row_records, ordered_words = [], []
        row_quotient_divisions = 0
        for u in range((1 << (b - 1)) + 1, 1 << b, 2):
            remainder = n % u
            row = {'u': u, 'N_remainder_u': remainder, 'divides_N': remainder == 0}
            if remainder == 0:
                v = n // u
                row_quotient_divisions += 1
                valid = (v.bit_length() == b and v % 2 == 1 and u != v
                         and tiny_prime(u) and tiny_prime(v) and u * v == n)
                row.update({'quotient_v': v, 'valid_ordered_pair': valid})
                if valid:
                    ordered_words.append({'u': u, 'v': v,
                                          'word': format(u, f'0{b}b') + format(v, f'0{b}b')})
            row_records.append(row)
        t = 1 << (b - 2)
        require(len(row_records) == t and row_quotient_divisions == 2,
                'Unexpected fixed-row work count.')
        require({(row['u'], row['v']) for row in ordered_words} == {(p, q), (q, p)},
                'Independent row census differs from the sequence result.')
        require(len(ordered_words) == 2, 'Expected two distinct ordered words.')
        row_seconds = perf_counter() - started
        cases.append({
            'N': n, 'operand_bits': b, 'M_floor_sqrt_N': m,
            'sequence': {
                'A1_empty_product': 1, 'A_values_k_1_through_M': a_values,
                'coefficient_records_d_2_through_M': indicators,
                'sum_A': sum(a_values), 'q_from_1_plus_sum_A': q,
                'p_from_N_divided_by_q': p, 'transition_positions': transitions,
                'coefficient_one_positions': coefficient_ones,
                'dense_ones_length': q - 1,
                'run_length_encoding': [{'value': 1, 'length': q - 1},
                                        {'value': 0, 'length': m - q + 1}],
                'run_length_formula': 'A_1..A_M = 1^(q-1) followed by 0^(M-q+1).',
                'run_length_obtained_after_dense_sequence_evaluation': True,
                'work_counts': {
                    'divisibility_remainders_for_coefficients': m - 1,
                    'floor_quotients_for_independent_identity_check': 2 * (m - 1),
                    'prefix_product_updates': m - 1,
                    'A_terms_summed': m,
                    'result_divisibility_check': 1,
                    'result_quotient_division': 1,
                },
            },
            'row_census': {
                'rows': row_records, 'odd_exact_b_bit_rows': t,
                'remainder_tests': t, 'quotient_divisions_after_zero_remainder': row_quotient_divisions,
                'ordered_words': ordered_words,
                'interpretation': 'Ordinary divisibility testing (trial division) on every fixed odd b-bit row.',
            },
            'count_comparison': {
                'old_raw_binary_words': 1 << (2 * b),
                'old_eligible_ordered_distinct_odd_b_bit_product_checks': t * (t - 1),
                'fixed_row_remainder_tests': t,
                'fixed_row_quotient_divisions': row_quotient_divisions,
                'operations_have_different_costs': True,
                'runtime_speedup_claimed': False,
            },
            'validated_result_p_gt_q': {'p': p, 'q': q},
            'seconds_diagnostic': {'sequence_and_result_checks': sequence_seconds,
                                   'row_census_and_result_comparison': row_seconds},
        })

    # No earlier reference record is read until all current outputs pass.
    prior_path = RSA_ROOT / 'artifacts' / 'algebraic-sequences' / 'round14' / 'experiment' / 'results.json'
    prior = json.loads(prior_path.read_text())
    prior_cases = {case['N']: case for case in prior['cases']}
    for case in cases:
        previous = prior_cases[case['N']]
        comparison = case['count_comparison']
        require(previous['candidate_words_evaluated'] == comparison['old_raw_binary_words'],
                'Prior raw-word count differs.')
        require(previous['domain_candidates_with_exact_product_check'] ==
                comparison['old_eligible_ordered_distinct_odd_b_bit_product_checks'],
                'Prior eligible-product count differs.')
        require(previous['reported_order_p_gt_q'] == case['validated_result_p_gt_q'],
                'Prior validated result differs.')
        require(previous['accepted_routes'] == case['row_census']['ordered_words'],
                'Prior accepted word encodings differ.')
        comparison['prior_record_matches'] = True
    clock = get_clock_info('perf_counter')
    result = {
        'byline': 'Dom the Developer', 'passed': True,
        'fixed_targets': list(TARGETS), 'maximum_N': MAX_N,
        'maximum_operand_bits': MAX_OPERAND_BITS,
        'coefficient_interpretation': 'In Z[X]/(X^d-1), X^N has canonical representative X^(N%d). Its constant coefficient is 1 exactly when that exponent is zero.',
        'method_scope': 'Fixed elementary identity validation and trial-division row census, with no scalable input interface.',
        'prior_records_read_only_after_current_output_validation': True,
        'prior_record_sha256': sha256(prior_path.read_bytes()).hexdigest(),
        'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'runtime': {'python': sys.version.split()[0], 'implementation': platform.python_implementation(),
                    'system': platform.system(), 'machine': platform.machine(),
                    'clock': clock.implementation, 'clock_resolution_seconds': clock.resolution},
        'large_product_dataset_accessed': False, 'rsa_sized_experiment_performed': False,
        'runtime_speedup_claimed': False, 'novel_factoring_algorithm_claimed': False,
        'scope_warning': 'The run-length representation records the already found transition. It is not an independent method to compute that transition.',
        'totals': {
            'cases': len(cases),
            'coefficient_remainder_tests': sum(c['sequence']['work_counts']['divisibility_remainders_for_coefficients'] for c in cases),
            'floor_quotients_for_identity_checks': sum(c['sequence']['work_counts']['floor_quotients_for_independent_identity_check'] for c in cases),
            'A_terms_summed': sum(c['M_floor_sqrt_N'] for c in cases),
            'old_raw_words': sum(c['count_comparison']['old_raw_binary_words'] for c in cases),
            'old_eligible_product_checks': sum(c['count_comparison']['old_eligible_ordered_distinct_odd_b_bit_product_checks'] for c in cases),
            'fixed_row_remainder_tests': sum(c['row_census']['remainder_tests'] for c in cases),
            'fixed_row_quotient_divisions': sum(c['row_census']['quotient_divisions_after_zero_remainder'] for c in cases),
        },
        'elapsed_seconds_diagnostic_before_output': perf_counter() - started_all,
        'cases': cases,
    }
    (RESULT_DIR / 'results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'passed': True, 'totals': result['totals'],
          'cases': [{'N': c['N'], 'M': c['M_floor_sqrt_N'],
                     'A': c['sequence']['A_values_k_1_through_M'],
                     'result': c['validated_result_p_gt_q'],
                     'counts': c['count_comparison']} for c in cases]}, indent=2))


if __name__ == '__main__':
    main()
