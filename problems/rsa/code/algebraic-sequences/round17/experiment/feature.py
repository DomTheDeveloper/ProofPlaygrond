"""Bounded product-only structural features. By Dom the Developer.

Conditional domain: distinct odd equal-width operands. No promise validation,
factor discovery, or graph-label discovery is performed. All operations after
bit_length inspect at most five product suffix bits.
"""


def predict_feature(N):
    """Read only N; return exact low XOR residues and a join or bound."""
    if type(N) is not int or N <= 0:
        raise ValueError('Expected a positive integer.')
    B = N.bit_length()
    if not 64 <= B <= 4096 or N & 1 != 1:
        raise ValueError('The fixed experiment accepts odd 64..4096-bit products.')
    b = (B + 1) // 2
    r8, r16 = N & 7, N & 15
    result = {'product_bits': B, 'derived_operand_bits': b,
              'product_mod8': r8, 'low_xor_bits': r8 - 1,
              'conditional_xor_mod16': r16 - 1 if r8 in (3, 5) else None,
              'conditional_xor_mod32': (N & 31) - 1 if r16 in (3, 13) else None}
    if r8 & 3 == 3:
        result.update(kind='exact', join=2 * b - 1)
    elif r8 == 5:
        result.update(kind='exact', join=2 * b - 2)
    else:
        result.update(kind='upper_bound', join_upper_bound=2 * b - 3)
    return result


if __name__ == '__main__':
    raise SystemExit('Use the fixed experiment or recorded validator; no input CLI exists.')
