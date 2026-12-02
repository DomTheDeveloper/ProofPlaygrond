"""Fixed exact checks of supplied abstract box-polynomial data.

No command-line target, unknown-factor input, network access, or recovery
routine is provided.  Large values are box-width parameters, not moduli.
"""

from collections import defaultdict
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import comb
from pathlib import Path
import json
import platform
import time

from box_minor import box_coefficient, construct_box_minor, verify_minor_structure


def legacy_module():
    source = Path(__file__).resolve().parents[2] / 'round_xi/joint_errors/verify_joint_observations.py'
    specification = spec_from_file_location('bounded_round_xi_reference', source)
    module = module_from_spec(specification)
    specification.loader.exec_module(module)
    return module


def main():
    started = time.perf_counter()
    previous = legacy_module()
    counts = defaultdict(int)

    for width in range(1, 17):
        for order in range(1, 9):
            full = previous.power([1] * width, order)
            for degree in range(-2, 25):
                assert box_coefficient(width, order, degree) == previous.coefficient(full, degree)
                counts['coefficient_comparisons_with_full_small_polynomials'] += 1

    for H in range(1, 17):
        for r in range(1, 7):
            _, old_weights, old_denominators, old_matrix = previous.observations(H, r)
            new = construct_box_minor(H, r)
            assert new.matrix == tuple(map(tuple, old_matrix))
            assert new.weights == tuple(old_weights)
            assert new.materialize_denominators() == tuple(old_denominators)
            counts['round_xi_fixture_equivalence'] += 1
            assert previous.determinant(new.matrix) == 1
            counts['independent_fraction_determinants'] += 1
            assert verify_minor_structure(new)
            counts['structural_and_reconstruction_checks'] += 1
            assert previous.inverse(new.matrix)[0] == list(new.weights)
            counts['independent_inverse_first_row_checks'] += 1

    large = []
    for width_exponent in (32, 128, 1024):
        H = 2**width_exponent + 19
        for r in range(1, 9):
            new = construct_box_minor(H, r)
            stable = construct_box_minor(2*r-1, r)
            assert new.matrix == stable.matrix and new.weights == stable.weights
            counts['large_encoded_width_stabilization'] += 1
            expected = []
            for k in range(r, 2*r):
                expected.append(tuple(comb(k+j-1, j) for j in range(2*r)))
            for k in range(r, 2*r):
                expected.append(tuple(0 if j<k else comb(j-1, j-k)
                                      for j in range(2*r)))
            assert new.matrix == tuple(expected)
            counts['independent_stable_closed_forms'] += 1
            assert verify_minor_structure(new)
            counts['large_structure_and_reconstruction_checks'] += 1
            denominator_values = new.materialize_denominators()
            reference = tuple(base**k for base in (H+1, H) for k in range(r, 2*r))
            assert denominator_values == reference
            counts['large_optional_denominator_checks'] += len(reference)
            if r == 8:
                large.append({'width_bits': H.bit_length(), 'r': r,
                              'matrix_dimension': 2*r,
                              'allocated_matrix_entries': (2*r)**2,
                              'largest_matrix_entry_bits': max(abs(x).bit_length() for row in new.matrix for x in row),
                              'largest_denominator_bits': max(x.bit_length() for x in denominator_values),
                              'full_width_polynomial_constructed': False})

    # Verify that the local structural checker rejects genuine corruption.
    from dataclasses import replace
    sample = construct_box_minor(3, 3)
    for row, column in ((0, 0), (3, 0), (3, 3), (5, 5)):
        altered = [list(values) for values in sample.matrix]
        altered[row][column] += 1
        assert not verify_minor_structure(replace(sample, matrix=tuple(map(tuple, altered))))
        counts['corrupted_certificate_rejections'] += 1

    for H, r in ((0, 1), (-1, 1), (1, 0), (1, -1), (True, 1), (1, False), (1.5, 2), (2, 1.5)):
        try:
            construct_box_minor(H, r)
        except ValueError:
            counts['invalid_input_rejections'] += 1
        else:
            raise AssertionError('invalid construction input accepted')

    directory = Path(__file__).parent
    result = {'status': 'all exact assertions passed',
              'scope': 'abstract supplied box-polynomial coefficients and observation minors',
              'counts': dict(counts), 'large_width_examples': large,
              'large_widths_are_not_integer_factorization_inputs': True,
              'arithmetic': 'Python integers; independent Fraction elimination from the bounded reference',
              'python_version': platform.python_version(),
              'module_sha256': sha256((directory/'box_minor.py').read_bytes()).hexdigest(),
              'verifier_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
              'round_xi_reference_sha256': sha256((directory.parents[1]/'round_xi/joint_errors/verify_joint_observations.py').read_bytes()).hexdigest(),
              'elapsed_seconds': round(time.perf_counter()-started, 6)}
    (directory/'box_minor_results.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
