#!/usr/bin/env python3
"""Verify the fixed generic quotient-block fixture. By Dom the Developer.

Only the Lean executable is configurable. This file has no target, factoring,
totient-computation, input-size or benchmark command-line interface.
"""
import argparse
from datetime import datetime, timezone
import hashlib
from itertools import groupby
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from time import perf_counter_ns


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fixture_function(family, q):
    if family == 0:
        return 1
    if family == 1:
        return q
    return (q * q + 3 * q + 1) % 17


def natural_division(n, d):
    return n // d if d else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default=shutil.which('lean'))
    args = parser.parse_args()
    require(bool(args.lean), 'Specify Lean 4.19.0 using --lean.')
    lean = str(Path(args.lean).resolve())
    root = Path(__file__).resolve().parent
    created_at = datetime.now(timezone.utc).isoformat()
    started = perf_counter_ns()
    sources = ['QuotientBlocks.lean', 'QuotientProbe.lean', 'verify_quotient.py', 'lean-toolchain']
    hashes = {name: sha(root / name) for name in sources}
    existing_sparse_files = ['SparsePrefix.lean', 'SparseProbe.lean', 'verify_sparse.py',
                             'README.md', 'sparse-verification.json', 'sparse-values.json',
                             'SparsePrefix-audit.txt', 'theorems.tsv']
    frozen = {name: sha(root / name) for name in existing_sparse_files if (root / name).exists()}
    if (root / 'sparse-verification.json').exists():
        previous = json.loads((root / 'sparse-verification.json').read_text())
        for name, digest in previous['source_sha256'].items():
            require(sha(root / name) == digest, 'A previously frozen sparse source changed: ' + name)
        require(sha(root / 'sparse-values.json') == previous['values_sha256'],
                'Previously frozen sparse values changed.')
    source = (root / 'QuotientBlocks.lean').read_text()
    require(re.findall(r'^import\s+(\S+)', source, re.M) == ['Std'], 'Unexpected proof dependency.')
    require(not re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe)\b', source),
            'Forbidden proof escape or custom axiom.')
    expected_names = {'CertifiedCollision.QuotientBlocks.' + name
                      for name in re.findall(r'^theorem\s+(\w+)', source, re.M)}
    require(len(expected_names) == 16, 'The theorem inventory changed.')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    require('version 4.19.0,' in version, 'Wrong Lean version.')
    stages = []
    with tempfile.TemporaryDirectory(prefix='quotient-block-check-') as directory:
        temporary = Path(directory)
        environment = dict(os.environ, LEAN_PATH=str(temporary))
        begin = perf_counter_ns()
        compiled = subprocess.run(
            [lean, '-DwarningAsError=true', '-o', str(temporary / 'QuotientBlocks.olean'),
             'QuotientBlocks.lean'], cwd=root, env=environment, text=True,
            capture_output=True, timeout=60)
        stages.append({'stage': 'fresh_compile_and_axiom_audit',
                       'elapsed_ns': perf_counter_ns() - begin,
                       'exit_code': compiled.returncode})
        log = compiled.stdout + compiled.stderr
        (root / 'QuotientBlocks-audit.txt').write_text(log)
        require(compiled.returncode == 0, 'Proof compilation failed: ' + log)
        audit = re.findall(
            r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
            log, re.M)
        require(len(audit) == len(expected_names) and {name for name, _ in audit} == expected_names,
                'Every theorem must be audited exactly once.')
        theorem_rows = [{'name': name, 'axioms': [a.strip() for a in text.split(',') if a.strip()]}
                        for name, text in audit]
        axioms = {a for row in theorem_rows for a in row['axioms']}
        require(axioms <= {'propext', 'Quot.sound'}, 'Unexpected axiom: ' + repr(axioms))
        begin = perf_counter_ns()
        executed = subprocess.run(
            [lean, '-DwarningAsError=true', '--run', 'QuotientProbe.lean'],
            cwd=root, env=environment, text=True, capture_output=True, timeout=60)
        stages.append({'stage': 'fresh_elaborate_and_execute_fixed_probe',
                       'elapsed_ns': perf_counter_ns() - begin,
                       'exit_code': executed.returncode})
        require(executed.returncode == 0 and not executed.stderr.strip(),
                'Probe failed: ' + executed.stdout + executed.stderr)
    groups = {tag: [] for tag in ('S', 'B', 'A', 'H')}
    field_counts = {'S': 11, 'B': 8, 'A': 7, 'H': 5}
    for line in executed.stdout.splitlines():
        fields = line.split()
        require(bool(fields) and fields[0] in groups, 'Unexpected executable output.')
        row = list(map(int, fields[1:]))
        require(len(row) == field_counts[fields[0]] and all(x >= 0 for x in row),
                'Malformed natural-number output row.')
        groups[fields[0]].append(row)
    begin = perf_counter_ns()
    expected = {tag: [] for tag in groups}
    quotient_evaluations = 0
    direct_function_evaluations = 0
    distinct_quotients = 0
    for n in range(65):
        for left in range(1, n + 3):
            indices = list(range(left, n + 1))
            quotients = [n // k for k in indices]
            quotient_evaluations += len(indices)
            runs = []
            position = left
            # Discover constant runs by exhaustive adjacent quotient comparison.
            # This reference does not use the endpoint formula right = n // q.
            for quotient, run in groupby(quotients):
                length = sum(1 for _ in run)
                runs.append((position, position + length - 1, quotient))
                position += length
            for family in range(3):
                direct_function_evaluations += len(indices)
                value = sum(fixture_function(family, q) for q in quotients)
                count = len(runs)
                expected['S'].append([n, left, family, value, value, len(indices),
                                      count, count + 1, count, len(indices), 1])
                reconstructed = []
                for index, (start, end, q) in enumerate(runs):
                    contribution = (end - start + 1) * fixture_function(family, q)
                    expected['B'].append([n, left, family, index, start, end, q, contribution])
                    reconstructed.extend(range(start, end + 1))
                require(reconstructed == indices, 'Independent reference partition failed.')
        index_to_quotient = {}
        quotient_to_index = {}
        for i in range(1, n + 1):
            q = n // i
            right = i
            while right < n and n // (right + 1) == q:
                right += 1
            recovered, next_q = n // right, n // (right + 1)
            require(q > 0 and i <= right <= n and right == n // q,
                    'Independent endpoint check failed.')
            require(recovered == q and next_q < q, 'Independent duality or maximality check failed.')
            require(index_to_quotient.setdefault(right, q) == q,
                    'Distinct positive quotients alias under inverse-quotient indexing.')
            require(quotient_to_index.setdefault(q, right) == right,
                    'A quotient has inconsistent inverse-quotient indices.')
            expected['A'].append([n, i, q, right, recovered, next_q, 1])
        distinct_quotients += len(quotient_to_index)
        for i in range(9):
            for j in range(9):
                nested = natural_division(natural_division(n, i), j)
                product = natural_division(n, i * j)
                require(nested == product, 'Independent floor-nesting reference failed.')
                expected['H'].append([n, i, j, nested, product])
    reference_ns = perf_counter_ns() - begin
    begin = perf_counter_ns()
    for tag in groups:
        require(len(groups[tag]) == len(expected[tag]), 'Coverage count changed: ' + tag)
        for index, (actual, reference) in enumerate(zip(groups[tag], expected[tag])):
            require(actual == reference, ('Mismatch', tag, index, actual, reference))
    comparison_ns = perf_counter_ns() - begin
    for name, digest in hashes.items():
        require(sha(root / name) == digest, 'New source changed during verification: ' + name)
    for name, digest in frozen.items():
        require(sha(root / name) == digest, 'Frozen sparse artifact changed: ' + name)
    values = {
        'author': 'Dom the Developer',
        'origin': 'Actual stdout from fresh Lean 4.19.0 elaboration and execution',
        'summary_fields': ['n', 'left', 'function_family', 'grouped_value', 'direct_value',
                           'covered_terms', 'function_evaluations', 'recursive_calls',
                           'block_count', 'expanded_index_count', 'expanded_range_equal'],
        'block_fields': ['n', 'initial_left', 'function_family', 'block_index',
                         'block_left', 'block_right', 'quotient', 'weighted_contribution'],
        'arithmetic_fields': ['n', 'i', 'quotient_n_div_i', 'right_endpoint',
                              'quotient_recovered_from_endpoint', 'next_quotient',
                              'entire_block_has_constant_quotient'],
        'nesting_fields': ['n', 'i', 'j', 'nested_floor_division', 'division_by_product'],
        'function_families': {'0': 'constant one', '1': 'identity q',
                              '2': '(q*q + 3*q + 1) modulo 17'},
        'groups': groups,
    }
    (root / 'quotient-values.json').write_text(json.dumps(values, indent=2) + '\n')
    (root / 'quotient-theorems.tsv').write_text('theorem\taxioms\n' + ''.join(
        row['name'] + '\t' + ', '.join(row['axioms']) + '\n' for row in theorem_rows))
    scalars = 8 * len(groups['S']) + 4 * len(groups['B']) + 5 * len(groups['A']) + 2 * len(groups['H'])
    elapsed = perf_counter_ns() - started
    receipt = {
        'author': 'Dom the Developer', 'status': 'passed_with_declared_scope',
        'created_at_utc': created_at, 'lean_version': version,
        'warnings_as_errors': True, 'fresh_isolated_import_directory': True,
        'proof_imports': ['Std'], 'new_theorem_count': len(theorem_rows),
        'audited_theorems': theorem_rows, 'allowed_axioms': sorted(axioms),
        'n_range_inclusive': [0, 64], 'initial_left_range': '1 through n+2, inclusive',
        'function_families': 3, 'distinct_n_values': 65,
        'distinct_n_left_pairs': sum(n + 2 for n in range(65)),
        'grouped_sum_cases': len(groups['S']), 'emitted_block_rows': len(groups['B']),
        'legal_start_arithmetic_cases': len(groups['A']),
        'floor_nesting_cases': len(groups['H']),
        'floor_nesting_positive_divisor_cases': 65 * 8 * 8,
        'floor_nesting_zero_divisor_cases': 65 * 17,
        'distinct_positive_quotient_index_pairs': distinct_quotients,
        'result_scalar_comparisons': scalars,
        'comparison_scope': 'Three fixed functions on every n=0..64 and positive left=1..n+2. Full emitted block traces are compared with independent runs found by exhaustive adjacent-quotient comparison; their full ordered interval expansions are checked. Arithmetic cases revisit legal starts, and nesting cases use i,j=0..8 with Lean natural division by zero equal to zero. Result scalars are correlated outputs, not independent trials; input coordinates and block sequence indices are excluded.',
        'actual_instrumented_totals': {
            'grouped_function_evaluations': sum(row[6] for row in groups['S']),
            'grouped_recursive_calls': sum(row[7] for row in groups['S']),
            'covered_original_terms': sum(row[5] for row in groups['S']),
        },
        'counter_scope': 'Counters belong to the certified grouped routine: one supplied-function evaluation per active block, one terminal call, and exact accounted-for original terms. covered_terms counts interval cardinality, not performed termwise evaluations. Trace output, direct reference sums, arithmetic validation, multiplication/division bit complexity, allocation and instrumentation overhead are excluded.',
        'independent_reference_quotient_evaluations': quotient_evaluations,
        'independent_direct_function_evaluations': direct_function_evaluations,
        'reference_elapsed_ns': reference_ns, 'comparison_elapsed_ns': comparison_ns,
        'stages': stages, 'elapsed_before_receipt_assembly_ns': elapsed,
        'timing_scope': 'Includes frozen-file checks, source snapshots, version check, fresh proof compilation, probe elaboration/execution, output parsing, independent references, comparisons, audit/value/theorem-file writes, and final hash checks. Excludes receipt assembly/serialization/write. Stage durations are nested within the total; this is one correctness run, not a speed benchmark.',
        'source_sha256': hashes, 'values_sha256': sha(root / 'quotient-values.json'),
        'preserved_sparse_artifact_sha256': frozen,
        'formal_scope': 'Actual generic quotient-grouped sum and returned block records; exact direct sum from any positive left through n, including the requested left=2; exact ordered interval partition; sufficient structural fuel and termination; positive constant-quotient endpoints and strict next-quotient drop; floor nesting; positive-quotient self-duality and inverse-quotient index injectivity; exact source-level function-evaluation/call counters.',
        'not_formalized': ['The summatory totient identity or a full totient algorithm',
                           'The separate Python scalar recurrence or cache implementation',
                           'Cache array bounds, a cache representation, or end-to-end refinement',
                           'An asymptotic group-count, runtime, bit-complexity, or memory bound',
                           'A cryptographic-size evaluator or factor-recovery procedure'],
        'factor_recovery_trials': 0, 'cryptographic_size_evaluations': 0,
    }
    (root / 'quotient-verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({key: receipt[key] for key in (
        'status', 'new_theorem_count', 'grouped_sum_cases', 'emitted_block_rows',
        'legal_start_arithmetic_cases', 'floor_nesting_cases',
        'distinct_positive_quotient_index_pairs', 'result_scalar_comparisons',
        'actual_instrumented_totals', 'elapsed_before_receipt_assembly_ns')}, indent=2))


if __name__ == '__main__':
    main()
