#!/usr/bin/env python3
"""Fixed structural prediction validation. Public byline: Dom the Developer.

All predictions use only N and precede the runner's inspection of reference
factor/graph labels. The original catalogue is read without modification.
"""
from collections import Counter
from hashlib import sha256
import importlib.util
import json
import gzip
from math import isqrt
from pathlib import Path
import platform
import sys

ROOT = Path(__file__).resolve().parent
RSA_ROOT = ROOT.parents[3]
RESULT_DIR = RSA_ROOT / 'artifacts' / 'algebraic-sequences' / 'round16' / 'product_join'
EXPECTED_PRODUCTS = (35, 143, 323, 391, 437, 493, 527, 551, 589, 667, 713, 899,
                     1517, 1591, 1739, 1763, 1927, 1961, 2021, 2173, 2183,
                     2257, 2279, 2419, 2491, 2501, 2537, 2623, 2773, 2867,
                     3127, 3233, 3599)
EXPECTED_CENSUS_SHA256 = 'e299552347226d1dcdf68e991e033d7b960ee48d2f2893ac12acb6030686b387'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    require(len(sys.argv) == 1, 'This fixed validator accepts no arguments.')
    predictor_path = ROOT / 'predictor.py'
    spec = importlib.util.spec_from_file_location('fixed_join_predictor', predictor_path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    baseline_path = RSA_ROOT / 'artifacts' / 'algebraic-sequences' / 'round16' / 'experiment' / 'results.json.gz'
    baseline_bytes = gzip.decompress(baseline_path.read_bytes())
    baseline_hash = sha256(baseline_bytes).hexdigest()
    require(baseline_hash == EXPECTED_CENSUS_SHA256, 'The fixed reference snapshot differs.')
    baseline = json.loads(baseline_bytes)
    inputs = tuple(case['N'] for case in baseline['cases'])
    require(inputs == EXPECTED_PRODUCTS and len(inputs) == 33 and max(inputs) <= 3599,
            'Expected exactly the fixed 33 products within the numeric cap.')

    # The predictor module has no imports or reference-data access. No p, q
    # or graph label is passed to it; all predictions are completed first.
    predictions = {N: module.predict_join(N) for N in inputs}

    rows = []
    residues4, residues8, low3_populations = Counter(), Counter(), Counter()
    exact_conditions = Counter()
    exact_count = bound_count = tight_bounds = strict_bounds = 0
    for case in baseline['cases']:
        N, p, q, true_b = case['N'], case['p'], case['q'], case['b']
        require(3 <= true_b <= 6 and 1 < q < p <= 63 and p * q == N
                and p.bit_length() == q.bit_length() == true_b,
                'Invalid reference width/product/order.')
        require(all(prime % divisor for prime in (p, q)
                    for divisor in range(2, isqrt(prime) + 1)), 'Reference primality failed.')
        pb, qb = format(p, f'0{true_b}b'), format(q, f'0{true_b}b')
        words = [pb + qb, qb + pb]
        positions = [i + 1 for i, (left, right) in enumerate(zip(*words)) if left != right]
        actual_d = positions[-1]
        gap, valuation = p - q, 0
        while gap % 2 == 0:
            valuation += 1
            gap //= 2
        require(actual_d == 2 * true_b - valuation == case['last_differing_position_d'],
                'Word, valuation and saved graph coordinates differ.')
        prediction = predictions[N]
        require(prediction['derived_operand_bits'] == true_b, 'Derived width differs.')
        actual_low3 = (p ^ q) % 8
        require(prediction['predicted_operand_xor_low3'] == actual_low3 == (N - 1) % 8,
                'N-only low-three-XOR-bit identity failed.')
        residues4[prediction['N_mod4']] += 1
        residues8[prediction['N_mod8']] += 1
        low3_populations[actual_low3] += 1
        if prediction['kind'] == 'exact':
            require(prediction['d'] == actual_d, 'Exact join prediction failed.')
            exact_count += 1
            exact_conditions[prediction['condition']] += 1
            slack = None
        else:
            require(prediction['kind'] == 'upper_bound'
                    and actual_d <= prediction['d_upper_bound'], 'Join bound failed.')
            bound_count += 1
            slack = prediction['d_upper_bound'] - actual_d
            tight_bounds += slack == 0
            strict_bounds += slack > 0
        rows.append({'N': N, 'N_bits': N.bit_length(), 'prediction': prediction,
                     'ground_truth': {'p': p, 'q': q, 'operand_bits': true_b,
                                      'word_length': 2 * true_b, 'canonical_words': words,
                                      'actual_join_position_d': actual_d,
                                      'v2_p_minus_q': valuation,
                                      'operand_xor': p ^ q, 'operand_xor_low3': actual_low3},
                     'prediction_passed': True, 'upper_bound_slack': slack})
    require(exact_count + bound_count == 33 and tight_bounds + strict_bounds == bound_count,
            'Summary counts do not partition the catalogue.')
    by_N = {row['N']: row for row in rows}
    counterexample_rows = []
    for N, expected_p, expected_q in ((1591, 43, 37), (1927, 47, 41)):
        row = by_N[N]
        truth = row['ground_truth']
        require((truth['p'], truth['q']) == (expected_p, expected_q)
                and N % 16 == 7 and row['N_bits'] == 11 and truth['operand_bits'] == 6,
                'Fixed mod16 collision changed.')
        counterexample_rows.append({'N': N, 'N_mod16': N % 16, 'product_bits': row['N_bits'],
                                    'p': truth['p'], 'q': truth['q'], 'operand_bits': 6,
                                    'operand_xor': truth['operand_xor'],
                                    'operand_xor_mod16': truth['operand_xor'] % 16,
                                    'N_minus_1_mod16': (N - 1) % 16})
    require([row['operand_xor_mod16'] for row in counterexample_rows] == [14, 6],
            'Expected the stated two different mod16 XOR values.')
    require(sha256(gzip.decompress(baseline_path.read_bytes())).hexdigest() == baseline_hash,
            'The reference file changed during validation.')
    result = {
        'byline': 'Dom the Developer', 'passed': True,
        'scope': 'Separate N-only structural prediction on the existing 33 forward-generated cases.',
        'conditional_assumption': 'N has two distinct odd prime factors of the same bit width.',
        'coordinate_definition': 'Last differing 1-based position d in the m=2b-bit words p||q and q||p, counted from the left.',
        'predictor_input_fields': ['N'], 'factor_or_graph_lookup_used_by_predictor': False,
        'all_predictions_completed_before_ground_truth_label_inspection': True,
        'fixed_numeric_cap': 3599, 'fixed_operand_bit_cap': 6,
        'RSA_inputs_accessed': False, 'factor_recovery_performed': False,
        'scaling_or_speed_claimed': False,
        'reference_path_relative_to_result_directory': '../experiment/results.json.gz',
        'reference_encoding': 'gzip; SHA256 refers to decompressed JSON bytes',
        'reference_sha256': baseline_hash,
        'source_sha256': {'predictor.py': sha256(predictor_path.read_bytes()).hexdigest(),
                          'validate_fixed_join.py': sha256(Path(__file__).read_bytes()).hexdigest()},
        'counts': {'cases': len(rows), 'width_predictions_correct': len(rows),
                   'low_three_xor_predictions_correct': len(rows),
                   'exact_join_predictions': exact_count,
                   'exact_predictions_by_condition': dict(exact_conditions),
                   'upper_bound_predictions': bound_count, 'all_upper_bounds_valid': True,
                   'upper_bounds_tight_in_this_catalogue': tight_bounds,
                   'upper_bounds_strict_in_this_catalogue': strict_bounds,
                   'N_mod4_populations': {str(k): v for k, v in sorted(residues4.items())},
                   'N_mod8_populations': {str(k): v for k, v in sorted(residues8.items())},
                   'predicted_low3_xor_populations': {str(k): v for k, v in sorted(low3_populations.items())},
                   'product_bit_length_populations': {str(k): v for k, v in sorted(Counter(row['N_bits'] for row in rows).items())}},
        'rows': rows,
        'mod16_counterexample': {
            'rows': counterexample_rows,
            'same_observation': {'N_mod16': 7, 'product_bits': 11, 'operand_bits': 6},
            'different_required_xor_mod16_values': [14, 6],
            'naive_mod16_identity_refuted': '(p XOR q)%16 == (N-1)%16 is false for N=1591.',
            'scope': 'The observation (N mod16, product bit length, operand bit length) does not determine XOR mod16. This does not rule out methods that inspect the full N.'},
        'environment': {'python': sys.version.split()[0], 'implementation': platform.python_implementation(),
                        'system': platform.system(), 'machine': platform.machine()},
    }
    RESULT_DIR.mkdir(parents=True, exist_ok=True)
    (RESULT_DIR / 'results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'passed': True, 'counts': result['counts'],
                     'upper_bound_cases': [{'N': row['N'], 'prediction': row['prediction'],
                                           'actual_d': row['ground_truth']['actual_join_position_d'],
                                           'slack': row['upper_bound_slack']}
                                          for row in rows if row['prediction']['kind'] == 'upper_bound'],
                     'mod16_counterexample': result['mod16_counterexample']}, indent=2))


if __name__ == '__main__':
    main()
