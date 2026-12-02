#!/usr/bin/env python3
"""Fixed toy controls for quadratic aggregate parity and true periods.

For each fixed odd D <= 101 this independently enumerates
    G_D(x) = #{0 <= y < D : x*x-y*y = 1 (mod D)}
and sums the corresponding remainder corrections over the same y range.
No modulus or target is accepted as an input, and no factors are sought or
reported. The three fixed even controls illustrate the necessity of oddness.

The universal argument is finite pairing: y and (-y) mod D have equal
squares, and for odd D their sole fixed point is y=0. Consequently
    G_D(x) = 1_{D divides x*x-1} + 2*B_D(x),
where B_D counts solutions with 1 <= y <= (D-1)/2. In particular G mod 2 is
the root indicator. Together with RootPeriod's theorem this establishes
full least period D for G and for H=D*G-D. The bounded checks here support
that argument but do not replace it or formally verify this Python program.

Assertion counts include each successful Audit.require call exactly once.
Each has a unique (suite, parameter tuple) key. Output records, loop cells,
bookkeeping integrity checks, and implications explained in prose are not
counted as additional assertions.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import platform
import sys


ODD_MODULI = tuple(range(1, 102, 2))
EVEN_CONTROLS = (2, 4, 8)


class Audit:
    def __init__(self):
        self.counts = Counter()
        self.keys = set()

    def require(self, suite, parameters, condition):
        key = (suite, tuple(parameters))
        if key in self.keys:
            raise AssertionError(f'Duplicate assertion key: {key!r}')
        if not condition:
            raise AssertionError(f'Failed assertion: {key!r}')
        self.keys.add(key)
        self.counts[suite] += 1


def cyclic_period(word, shift):
    """Check every position of one complete, nonempty residue table."""
    return all(word[(index + shift) % len(word)] == value
               for index, value in enumerate(word))


def run_fixed_controls():
    audit = Audit()
    profiles = []
    odd_tables_for_hash = []
    for d in ODD_MODULI:
        audit.require('pairing_involution_and_square_preservation', (d,), all(
            0 <= (-y) % d < d
            and (-((-y) % d)) % d == y
            and (((-y) % d)**2 - y*y) % d == 0
            for y in range(d)))
        audit.require('pairing_has_only_zero_fixed_point', (d,), all(
            (((-y) % d == y) == (y == 0)) for y in range(d)))

        aggregate_word, correction_word, root_word = [], [], []
        for x in range(d):
            indicators = [int((x*x - y*y - 1) % d == 0) for y in range(d)]
            aggregate = sum(indicators)
            root = int((x*x - 1) % d == 0)
            paired_representatives = sum(indicators[y]
                                         for y in range(1, (d + 1)//2))
            # This floor sum and this remainder sum are separately evaluated;
            # neither is defined from the already computed aggregate count.
            floor_sum = sum((x*x - y*y - 1)//d - (x*x - y*y - 2)//d
                            for y in range(d))
            correction = sum((x*x - y*y - 2) % d - (x*x - y*y - 1) % d
                             for y in range(d))

            audit.require('explicit_pair_count_identity', (d, x),
                          aggregate == root + 2*paired_representatives)
            audit.require('aggregate_parity_recovers_root', (d, x),
                          aggregate % 2 == root)
            audit.require('floor_sum_equals_aggregate', (d, x), floor_sum == aggregate)
            audit.require('aggregate_correction_identity', (d, x),
                          correction == d*aggregate - d)
            audit.require('correction_parity_recovers_complement', (d, x),
                          correction % 2 == 1 - root)
            audit.require('correction_residue_mod_twice_modulus', (d, x),
                          correction % (2*d) == d*(1 - root))
            aggregate_word.append(aggregate)
            correction_word.append(correction)
            root_word.append(root)

        aggregate_parity = [value % 2 for value in aggregate_word]
        correction_parity = [value % 2 for value in correction_word]
        observed_periods = {name: [] for name in
                            ('aggregate', 'correction', 'aggregate_parity', 'correction_parity')}
        words = (('aggregate', aggregate_word),
                 ('correction', correction_word),
                 ('aggregate_parity', aggregate_parity),
                 ('correction_parity', correction_parity))
        # These d shifts represent each cyclic action exactly once. In
        # particular, no m and m+d are counted as separate period controls.
        for shift in range(1, d + 1):
            expected_period = shift % d == 0
            for name, word in words:
                actual_period = cyclic_period(word, shift)
                audit.require(name + '_periods_are_modulus_multiples', (d, shift),
                              actual_period == expected_period)
                if actual_period:
                    observed_periods[name].append(shift)
        profiles.append({
            'modulus': d,
            'residue_positions_checked': d,
            'shifts_checked_inclusive': [1, d],
            'observed_periods_in_tested_range': observed_periods,
            'least_positive_periods': {
                name: min(shift for shift in periods if shift > 0)
                for name, periods in observed_periods.items()},
            'aggregate_min': min(aggregate_word),
            'aggregate_max': max(aggregate_word),
            'correction_min': min(correction_word),
            'correction_max': max(correction_word),
        })
        odd_tables_for_hash.append([d, aggregate_word, correction_word, root_word])

    even_counterexamples = []
    for d in EVEN_CONTROLS:
        aggregate_word = [sum((x*x - y*y - 1) % d == 0 for y in range(d))
                          for x in range(d)]
        correction_word = [sum((x*x - y*y - 2) % d - (x*x - y*y - 1) % d
                               for y in range(d)) for x in range(d)]
        root_word = [int((x*x - 1) % d == 0) for x in range(d)]
        mismatches = [x for x in range(d) if aggregate_word[x] % 2 != root_word[x]]
        aggregate_period = min(shift for shift in range(1, d + 1)
                               if cyclic_period(aggregate_word, shift))
        correction_period = min(shift for shift in range(1, d + 1)
                                if cyclic_period(correction_word, shift))
        audit.require('even_control_parity_counterexample', (d,), bool(mismatches))
        audit.require('even_control_short_aggregate_period', (d,), aggregate_period < d)
        audit.require('even_control_short_correction_period', (d,), correction_period < d)
        audit.require('even_control_correction_identity_still_holds', (d,), all(
            correction_word[x] == d*aggregate_word[x] - d for x in range(d)))
        first = mismatches[0]
        even_counterexamples.append({
            'modulus': d,
            'aggregate_word': aggregate_word,
            'correction_word': correction_word,
            'root_indicator_word': root_word,
            'first_parity_mismatch': {
                'x': first, 'aggregate_parity': aggregate_word[first] % 2,
                'root_indicator': root_word[first]},
            'least_positive_aggregate_period': aggregate_period,
            'least_positive_correction_period': correction_period,
            'explanation': 'For even D, y=D/2 is another fixed point of negation.'})

    row_count = sum(ODD_MODULI)
    shift_count = sum(ODD_MODULI)
    expected_counts = {
        'pairing_involution_and_square_preservation': len(ODD_MODULI),
        'pairing_has_only_zero_fixed_point': len(ODD_MODULI),
        **{name: row_count for name in (
            'explicit_pair_count_identity', 'aggregate_parity_recovers_root',
            'floor_sum_equals_aggregate', 'aggregate_correction_identity',
            'correction_parity_recovers_complement', 'correction_residue_mod_twice_modulus')},
        **{name + '_periods_are_modulus_multiples': shift_count for name in
           ('aggregate', 'correction', 'aggregate_parity', 'correction_parity')},
        **{name: len(EVEN_CONTROLS) for name in (
            'even_control_parity_counterexample', 'even_control_short_aggregate_period',
            'even_control_short_correction_period', 'even_control_correction_identity_still_holds')},
    }
    if dict(audit.counts) != expected_counts or len(audit.keys) != sum(audit.counts.values()):
        raise AssertionError('Assertion-count bookkeeping mismatch')
    table_encoding = json.dumps(odd_tables_for_hash, separators=(',', ':')).encode()
    by_modulus = {profile['modulus']: profile for profile in profiles}
    return {
        'status': 'passed',
        'created_at_utc': datetime.now(timezone.utc).isoformat(),
        'python_version': sys.version.split()[0],
        'platform': platform.platform(),
        'fixed_odd_moduli': list(ODD_MODULI),
        'fixed_even_controls': list(EVEN_CONTROLS),
        'maximum_modulus': 101,
        'odd_moduli_count': len(ODD_MODULI),
        'distinct_odd_modulus_x_rows': row_count,
        'residue_pairs_in_odd_count_tables': sum(d*d for d in ODD_MODULI),
        'distinct_odd_modulus_shift_pairs': shift_count,
        'python_assertions': sum(audit.counts.values()),
        'unique_assertion_keys': len(audit.keys),
        'assertions_by_suite': dict(audit.counts),
        'expected_assertions_by_loop_formula': expected_counts,
        'counting_convention': 'Each successful Audit.require call has a unique '
                               '(suite, parameter tuple) key and is counted once. '
                               'Batched all(...) statements count as one assertion; '
                               'loop cells, report fields, and bookkeeping checks add no counts.',
        'checked_shift_semantics': 'For each fixed D, every position of the complete '
                                   'residue table is compared under each shift 1 <= m <= D. '
                                   'These shifts represent every cyclic action exactly once. '
                                   'The universal period statement follows from the separate proof, '
                                   'not from extrapolating this finite range.',
        'per_modulus': profiles,
        'named_edge_cases': {
            'unit_modulus': {'modulus': 1, 'aggregate_word': [1], 'correction_word': [0],
                            'least_positive_periods': by_modulus[1]['least_positive_periods']},
            'odd_prime_powers_beyond_primes': [9, 25, 27, 49, 81],
            'odd_nonsquarefree_with_distinct_primes': [45, 63, 75, 99],
            'reason_no_additional_hypothesis': 'The pairing uses only oddness; '
                                               'it assumes neither primality nor squarefreeness.'},
        'even_counterexamples': even_counterexamples,
        'odd_table_sha256_canonical_json': sha256(table_encoding).hexdigest(),
        'verifier_source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'universal_argument': [
            'G_D(x)=r_D(x)+2*B_D(x), where B_D counts paired representatives '
            '1 <= y <= (D-1)/2 and r_D(x)=1 iff D divides x*x-1.',
            'Thus G_D(x) mod 2=r_D(x). Any true aggregate period is a root-indicator '
            'period; RootPeriod implies it is divisible by odd D.',
            'Conversely D is a period directly from the defining congruence, '
            'so true aggregate periods are exactly multiples of D.',
            'H_D(x)=D*G_D(x)-D, and H_D(x) mod (2D)=D*(1-r_D(x)). '
            'Since D is odd, H_D(x) mod 2=1-r_D(x).',
            'G, H, G mod 2, and H mod 2 therefore all have least positive period D.'],
        'limitations': [
            'These are fixed bounded Python controls, not a Lean formalization of aggregate pairing '
            'or a formal refinement of Python execution.',
            'The referenced RootPeriod theorem is universal; this receipt does not rerun its Lean audit.',
            'A least-period theorem rules out a shorter complete-period cache for these sequences; '
            'it is not a lower bound for arbitrary summation algorithms.',
            'The sequence floor((x+1)/D)-floor(x/D) has least positive period D but its '
            'prefix telescopes to floor(N/D), illustrating why period alone does not imply hard summation.',
            'No general factorization evaluator, factor recovery, supplied target, cryptographic experiment, '
            'or asymptotic computational lower bound is included.'],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('aggregate-checks.json'))
    arguments = parser.parse_args()
    report = run_fixed_controls()
    arguments.output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({
        'status': report['status'],
        'odd_moduli_count': report['odd_moduli_count'],
        'maximum_modulus': report['maximum_modulus'],
        'python_assertions': report['python_assertions'],
        'unique_assertion_keys': report['unique_assertion_keys'],
        'even_counterexamples': [
            {key: example[key] for key in ('modulus', 'least_positive_aggregate_period',
                                          'least_positive_correction_period')}
            for example in report['even_counterexamples']],
    }, indent=2))


if __name__ == '__main__':
    main()
