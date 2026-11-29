"""Rigorous interval counts of all-powers local square-test survivors for #21."""

import json
from math import isqrt
from pathlib import Path

from local_obstruction import primes_through, stable_classes
from sum_search import balanced_domain

HERE = Path(__file__).resolve().parent
SCALE = 256


def cyclic_square(values):
    """Cyclic convolution with itself via carry-free integer multiplication."""
    length = len(values)
    width = (sum(values) ** 2).bit_length() // 8 + 1
    packed = int.from_bytes(b''.join(c.to_bytes(width, 'little') for c in values), 'little')
    raw = (packed * packed).to_bytes((2 * length - 1) * width, 'little')
    out = [0] * length
    for j in range(2 * length - 1):
        out[j % length] += int.from_bytes(raw[j * width : (j + 1) * width], 'little')
    return out


def moment_mass(p, allowed):
    values = [0] * p
    for residue in allowed:
        values[residue] = 1
    for _ in range(3):
        values = cyclic_square(values)
    count = len(allowed)
    assert sum(values) == count**8
    # Parseval for the eighth convolution power. Conjugate frequencies pair up.
    mass = p * sum(x*x for x in values) - count**16
    assert mass >= 0 and mass % 2 == 0
    return mass // 2


def ceil_sixteenth_root(value):
    root = value
    for _ in range(4):
        root = isqrt(root)
    return root + int(root**16 < value)


def moment_bound(p, allowed):
    return min(len(allowed), ceil_sixteenth_root(moment_mass(p, allowed)))


def progression_counts(n, halves):
    """Lengths of the consecutive t intervals for H = anchor + period*t."""
    m2, r2 = stable_classes(n, 2)
    m3, r3 = stable_classes(n, 3)
    period = m2 * m3
    anchors = [a + m2 * ((b - a) * pow(m2, -1, m3) % m3) for a in r2 for b in r3]
    assert len(set(anchors)) == len(anchors)
    return [[(hi-1-anchor)//period - (lo-1-anchor)//period for anchor in anchors]
            for lo, hi in halves]


def certify(n):
    lo, hi, split = balanced_domain(n, 1024)
    lengths = progression_counts(n, [(lo, split), (split, hi)])
    period = classes = error_weil = error_moment = scaled_error = scale_power = 1
    coarse = {}
    scaled = {}
    coefficients = []
    for prime_count, p in enumerate(primes_through(2000)[2:], 3):
        assert n % p != 0
        _, allowed = stable_classes(n, p)
        count = len(allowed)
        square = int(pow(n, (p-1)//2, p) == 1)
        mass = moment_mass(p, allowed)
        weil = min(count, isqrt(p) + 1 + square)
        moment = min(count, ceil_sixteenth_root(mass))
        # Round both upper bounds upwards on the same rational grid. The
        # smaller bound is still valid at this prime, before taking products.
        weil_scaled = isqrt(SCALE**2 * p) + 1 + SCALE * square
        moment_scaled = ceil_sixteenth_root(mass * SCALE**16)
        local_scaled = min(count * SCALE, weil_scaled, moment_scaled)
        period *= p
        classes *= count
        error_weil *= p * weil + count
        error_moment *= p * moment + count
        scaled_error *= p * local_scaled + count * SCALE
        scale_power *= SCALE

        first_lengths = [row[0] for row in lengths]
        coarse_constant = 1 + period.bit_length()
        def lower(length, error):
            return (length * classes - coarse_constant * error) // period
        weil_counts = [lower(length, error_weil) for length in first_lengths]
        moment_counts = [lower(length, error_moment) for length in first_lengths]
        if min(*weil_counts, *moment_counts) > 0:
            record = dict(prime_count=prime_count, last_prime=p, weil_counts=weil_counts,
                          moment_counts=moment_counts, progression_lengths=first_lengths,
                          odd_period_bits=period.bit_length())
            coarse['last_joint_certificate'] = record
            if p == 997:
                coarse['through_997'] = record

        # log(2) < 7/10. This integer dominates 1 + log(period).
        constant = 1 + (7 * period.bit_length() + 9) // 10
        lower_counts = []
        relative_error_bounds = []
        for row in lengths:
            main_numerator = sum(row) * classes * scale_power
            error_numerator = len(row) * constant * scaled_error
            lower_counts.append((main_numerator - error_numerator) // (period * scale_power))
            relative_error_bounds.append((10**45 * error_numerator + main_numerator - 1) // main_numerator)
        if min(lower_counts) <= 0:
            break
        record = dict(prime_count=prime_count, last_prime=p, guaranteed_survivors=lower_counts,
                      relative_error_bound_in_units_of_1e_minus_45=relative_error_bounds,
                      progression_lengths=lengths, odd_period_bits=period.bit_length())
        scaled['last_scaled_certificate'] = record
        if p in (997, 1097):
            scaled[f'scaled_through_{p}'] = record
        coefficients.append([p, count, weil, moment, local_scaled])
    assert 'through_997' in coarse and 'scaled_through_1097' in scaled
    return {**coarse, **scaled, 'next_prime_after_scaled_certificate': p,
            'coefficient_scale': SCALE, 'local_bounds': coefficients}


if __name__ == '__main__':
    from decimal import Decimal

    n = int(json.loads((HERE.parent/'interval-study'/'cases.json').read_text())['21']['N'])
    result = certify(n)
    (HERE/'fourier_survivors.json').write_text(json.dumps(result, indent=1) + '\n')
    for label in ('through_997', 'last_joint_certificate'):
        row = result[label]
        print(label, row['last_prime'], [f'{Decimal(x):.7E}' for x in row['moment_counts']])
    row = result['last_scaled_certificate']
    print(row['prime_count'], row['last_prime'], [f'{Decimal(x):.7E}' for x in row['guaranteed_survivors']])
