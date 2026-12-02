"""Bounded N-only structural predictor. Public byline: Dom the Developer.

Conditional domain: a product of distinct odd primes of the same bit width.
This function does not test that promise, access labels, or return factors.
"""


def predict_join(N):
    """Inspect only N; predict three XOR bits and an exact join or bound."""
    if type(N) is not int or not (35 <= N <= 3599) or N % 2 != 1:
        raise ValueError('N must be odd and within the fixed range 35..3599.')
    b = (N.bit_length() + 1) // 2
    if not (3 <= b <= 6):
        raise ValueError('The fixed equal-operand-width domain is 3..6 bits.')
    low3 = (N - 1) % 8
    result = {'N': N, 'derived_operand_bits': b, 'word_length': 2 * b,
              'N_mod4': N % 4, 'N_mod8': N % 8,
              'predicted_operand_xor_low3': low3,
              'predicted_operand_xor_low3_bits': format(low3, '03b')}
    if N % 4 == 3:
        result.update({'kind': 'exact', 'condition': 'N mod4 =3', 'd': 2 * b - 1})
    elif N % 8 == 5:
        result.update({'kind': 'exact', 'condition': 'N mod8 =5', 'd': 2 * b - 2})
    else:
        if N % 8 != 1:
            raise ValueError('Unexpected residue for an odd input.')
        result.update({'kind': 'upper_bound', 'condition': 'N mod8 =1',
                       'd_upper_bound': 2 * b - 3})
    return result


if __name__ == '__main__':
    raise SystemExit('Run the fixed no-argument validator; this module has no input CLI.')
