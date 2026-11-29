"""Integer bounds for the coverage and for the occurrence of a short center."""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt, prod

from center import schedule


def binary_exponent(fraction):
    """Largest nonnegative k such that fraction is strictly below 2**(-k)."""
    ratio = fraction.denominator // fraction.numerator
    k = ratio.bit_length() - 1
    if fraction.numerator << k >= fraction.denominator:
        k -= 1
    assert fraction < Fraction(1, 1 << k) and fraction >= Fraction(1, 1 << (k + 1))
    return k


def sample_bounds():
    x, height = 1 << 1023, 1 << 512
    rows = list(schedule(739))
    odd = [p for p, _, _ in rows if p != 2]
    modulus = 8 * prod(odd)
    # r=1 mod 4 and (2/r)=1 force r=1 mod 8. At every other prime r is a nonzero square.
    classes = prod((p - 1) // 2 for p in odd)
    r_upper = ((x + modulus - 1) // modulus) * classes
    # BMOR, theorem 1.2 for theta, yields each of these prime population bounds.
    lower_pairs = Fraction(x*x, 3000**2)
    bad_fraction = Fraction(r_upper * x, 1400) / lower_pairs
    # For squarefree m and either sign, each hidden prime of g=delta*t lies in
    # one class modulo (m/delta)*a**2. Round every radical upwards at 40 bits.
    scale = 1 << 40
    count_short = Fraction(0)
    for p, helper, m in rows:
        divisors = [1, m] if helper is None else [1, p, helper, m]
        upper_sqrt = Fraction(isqrt(m * scale**2) + 1, scale)
        upper_inv_sqrt = Fraction(scale, isqrt(m * scale**2))
        for delta in divisors:
            count_short += 2 * height * (height + 1) * upper_sqrt / delta
            # 1 + log(2**512) < 356.
            count_short += 4 * x * 356 * upper_inv_sqrt
    short_fraction = count_short / lower_pairs
    return dict(number_of_twists=len(rows), last_index_prime=odd[-1], max_multiplier=max(m for _, _, m in rows),
                crt_modulus_bits=modulus.bit_length(), crt_modulus=str(modulus), crt_classes=str(classes),
                no_split_exponent=binary_exponent(bad_fraction), no_split_numerator=str(bad_fraction.numerator),
                no_split_denominator=str(bad_fraction.denominator), short_threshold_bits=512,
                short_split_exponent=binary_exponent(short_fraction), short_numerator=str(short_fraction.numerator),
                short_denominator=str(short_fraction.denominator))


def list_size(bits):
    with localcontext() as context:
        context.prec = 65
        limit = int((bits * Decimal(2).ln()) ** 2)
    # Round up by one integer to give an explicit conservative bound.
    rows = list(schedule(limit + 1))
    return dict(bits=bits, prime_cutoff_inclusive=limit+1, prime_count=len(rows), last_prime=rows[-1][0],
                max_multiplier=max(m for _, _, m in rows), max_helper=max(t or 0 for _, t, _ in rows))


if __name__ == '__main__':
    import json
    print(json.dumps(dict(unconditional_sample=sample_bounds(), conditional_lists=[list_size(1024), list_size(2048)]), indent=2))
