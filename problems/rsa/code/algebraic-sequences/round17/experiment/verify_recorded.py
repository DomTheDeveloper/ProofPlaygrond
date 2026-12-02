#!/usr/bin/env python3
"""Read-only exact verification of the recorded fixture. By Dom the Developer."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
from feature import predict_feature

ROOT = Path(__file__).resolve().parent
RSA_ROOT = ROOT.parents[3]
RESULT_DIR = RSA_ROOT / 'artifacts' / 'algebraic-sequences' / 'round17' / 'experiment'
FIXED_GROUPS = ((64, 20), (128, 20), (256, 20), (512, 20),
                (1024, 100), (2048, 20), (4096, 5))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_case(N, p, q, prediction):
    """Inspect supplied forward labels only after a separate prediction exists."""
    require(p > q > 1 and p & 1 == q & 1 == 1 and p * q == N,
            'Operand order, parity, or product mismatch.')
    b = p.bit_length()
    require(q.bit_length() == b and N.bit_length() == 2 * b,
            'The fixture requires equal operand widths and exact even product width.')
    require(prediction['product_bits'] == N.bit_length()
            and prediction['derived_operand_bits'] == b
            and prediction['product_mod8'] == N % 8, 'Product metadata mismatch.')
    pword, qword = format(p, f'0{b}b'), format(q, f'0{b}b')
    positions = [i + 1 for i, (x, y) in enumerate(zip(pword + qword, qword + pword))
                 if x != y]
    actual_join = positions[-1]
    gap = p - q
    valuation = (gap & -gap).bit_length() - 1
    H = p ^ q
    require(actual_join == 2 * b - valuation, 'Word and valuation joins disagree.')
    require(prediction['low_xor_bits'] == H % 8, 'Low-three-XOR prediction failed.')
    expected_available4 = N % 8 in (3, 5)
    expected_available5 = N % 16 in (3, 13)
    require((prediction['conditional_xor_mod16'] is not None) == expected_available4,
            'Four-bit availability differs.')
    require((prediction['conditional_xor_mod32'] is not None) == expected_available5,
            'Five-bit availability differs.')
    if expected_available4:
        require(prediction['conditional_xor_mod16'] == H % 16, 'Conditional mod16 failed.')
    if expected_available5:
        require(prediction['conditional_xor_mod32'] == H % 32, 'Conditional mod32 failed.')
    if prediction['kind'] == 'exact':
        require(prediction['join'] == actual_join, 'Exact join prediction failed.')
        slack = None
    else:
        require(prediction['kind'] == 'upper_bound'
                and actual_join <= prediction['join_upper_bound'], 'Join bound failed.')
        slack = prediction['join_upper_bound'] - actual_join
    return {'operand_bits': b, 'first_differing_position': positions[0],
            'actual_join': actual_join, 'difference_valuation': valuation,
            'actual_xor_mod8': H % 8, 'actual_xor_mod16': H % 16,
            'actual_xor_mod32': H % 32, 'bound_slack': slack}


def summarize(rows):
    exact = sum(row['prediction']['kind'] == 'exact' for row in rows)
    bounds = len(rows) - exact
    tight = sum(row['ground_truth']['bound_slack'] == 0 for row in rows)
    return {'cases': len(rows), 'width_correct': len(rows), 'low_xor_correct': len(rows),
            'exact_joins': exact, 'valid_bounds': bounds, 'tight_bounds': tight,
            'strict_bounds': bounds - tight,
            'conditional_mod16_available_and_correct': sum(row['prediction']['conditional_xor_mod16'] is not None for row in rows),
            'conditional_mod32_available_and_correct': sum(row['prediction']['conditional_xor_mod32'] is not None for row in rows),
            'residue_populations': {str(k): v for k, v in sorted(Counter(
                row['prediction']['product_mod8'] for row in rows).items())}}


def main():
    require(len(sys.argv) == 1, 'The fixed validator accepts no arguments.')
    path = RESULT_DIR / 'results.json'
    raw = path.read_bytes()
    result = json.loads(raw)
    require(tuple((g['product_bits'], g['counts']['cases']) for g in result['groups'])
            == FIXED_GROUPS, 'Unexpected group schedule.')
    rows = result['rows']
    require(len(rows) == 205, 'Expected exactly 205 fixed generated cases.')
    inputs = [int(row['N_hex'], 16) for row in rows]
    require(len(set(inputs)) == len(inputs), 'Repeated product.')
    predictions = [predict_feature(N) for N in inputs]
    for N, prediction, row in zip(inputs, predictions, rows):
        require(prediction == row['prediction'], 'Recorded prediction differs.')
        truth = check_case(N, int(row['p_hex'], 16), int(row['q_hex'], 16), prediction)
        require(truth == row['ground_truth'], 'Recorded ground truth differs.')
    require(summarize(rows) == result['counts'], 'Overall summary differs.')
    for group in result['groups']:
        group_rows = [row for row in rows if row['prediction']['product_bits'] == group['product_bits']]
        require(summarize(group_rows) == group['counts'], 'Group summary differs.')
        measure = group['feature_measurement']
        require(measure['calls_per_batch'] == measure['cycles_per_batch'] * len(group_rows),
                'Timing denominator differs.')
    require(path.read_bytes() == raw, 'The reference fixture changed.')
    print(json.dumps({'byline': 'Dom the Developer', 'passed': True,
                      'record_sha256': sha256(raw).hexdigest(), 'cases': len(rows),
                      'all_predictions_checked_before_labels': True,
                      'factor_recovery_performed': False, 'counts': result['counts']}, indent=2))


if __name__ == '__main__':
    main()
