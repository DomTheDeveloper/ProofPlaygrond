#!/usr/bin/env python3
"""Verify a fixed adjacent-cancellation fixture. By Dom the Developer.

Only the Lean executable is configurable. No target or recovery interface.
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
    return (q*q + 3*q + 1) % 17


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default=shutil.which('lean'))
    args = parser.parse_args()
    require(bool(args.lean), 'Specify Lean 4.19.0 using --lean.')
    lean = str(Path(args.lean).resolve())
    root = Path(__file__).resolve().parent
    created = datetime.now(timezone.utc).isoformat()
    started = perf_counter_ns()
    names = ['QuotientBlocks.lean', 'AdjacentCancellation.lean',
             'AdjacentProbe.lean', 'verify_adjacent.py', 'lean-toolchain']
    hashes = {name: sha(root/name) for name in names}
    require(hashes['QuotientBlocks.lean'] ==
            '2dd83e06cd764ada4aab76db3f46b0e7c7f08969b473a79328c3fb7aeed4578c',
            'Frozen quotient dependency changed.')
    source = (root/'AdjacentCancellation.lean').read_text()
    require(re.findall(r'^import\s+(\S+)', source, re.M) == ['QuotientBlocks'],
            'Unexpected new proof import.')
    require(not re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe)\b', source),
            'Forbidden proof escape or custom axiom.')
    expected_names = {'CertifiedCollision.AdjacentCancellation.'+name
                      for name in re.findall(r'^theorem\s+(\w+)', source, re.M)}
    require(len(expected_names) == 16, 'The theorem inventory changed.')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    require('version 4.19.0,' in version, 'Wrong Lean version.')
    stages = []
    with tempfile.TemporaryDirectory(prefix='adjacent-check-') as directory:
        temporary = Path(directory)
        environment = dict(os.environ, LEAN_PATH=str(temporary))
        for module in ('QuotientBlocks', 'AdjacentCancellation'):
            begin = perf_counter_ns()
            result = subprocess.run(
                [lean, '-DwarningAsError=true', '-o', str(temporary/(module+'.olean')),
                 module+'.lean'], cwd=root, env=environment, text=True,
                capture_output=True, timeout=60)
            stages.append({'stage': 'fresh_compile_'+module,
                           'elapsed_ns': perf_counter_ns()-begin, 'exit_code': result.returncode})
            log = result.stdout + result.stderr
            (root/(module+'-audit.txt')).write_text(log)
            require(result.returncode == 0, 'Proof compilation failed: '+log)
            if module == 'AdjacentCancellation':
                audit = re.findall(
                    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                    log, re.M)
                require(len(audit) == len(expected_names) and
                        {name for name, _ in audit} == expected_names,
                        'Every new theorem must be audited exactly once.')
                theorem_rows = [{'name': name,
                                 'axioms': [a.strip() for a in text.split(',') if a.strip()]}
                                for name, text in audit]
                axioms = {a for row in theorem_rows for a in row['axioms']}
                require(axioms <= {'propext', 'Quot.sound', 'Classical.choice'},
                        'Unexpected axiom: '+repr(axioms))
            else:
                dependency_count = len(re.findall(r"^'CertifiedCollision.QuotientBlocks\.", log, re.M))
                require(dependency_count == 16, 'Dependency theorem count changed.')
        begin = perf_counter_ns()
        result = subprocess.run([lean, '-DwarningAsError=true', '--run', 'AdjacentProbe.lean'],
                                cwd=root, env=environment, text=True,
                                capture_output=True, timeout=60)
        stages.append({'stage': 'fresh_elaborate_and_execute_probe',
                       'elapsed_ns': perf_counter_ns()-begin, 'exit_code': result.returncode})
        require(result.returncode == 0 and not result.stderr.strip(),
                'Probe failed: '+result.stdout+result.stderr)
    groups = {tag: [] for tag in ('S', 'B', 'A')}
    field_counts = {'S': 13, 'B': 13, 'A': 7}
    for line in result.stdout.splitlines():
        fields = line.split()
        require(fields and fields[0] in groups, 'Unexpected executable output.')
        row = list(map(int, fields[1:]))
        require(len(row) == field_counts[fields[0]] and all(x >= 0 for x in row),
                'Malformed natural-number row.')
        groups[fields[0]].append(row)
    begin = perf_counter_ns()
    expected = {tag: [] for tag in groups}
    prefix = [[0] for _ in range(3)]
    for family in range(3):
        for q in range(1, 65):
            prefix[family].append(prefix[family][-1]+fixture_function(family, q))
    for n in range(65):
        for left in range(1, n+3):
            indices = list(range(left, n+1))
            quotients = [n//k for k in indices]
            # Independent reference discovers runs from every individual quotient.
            # It does not use right=n//q to discover an endpoint.
            runs = []
            position = left
            for q, run in groupby(quotients):
                length = sum(1 for _ in run)
                runs.append((position, position+length-1, q))
                position += length
            for family in range(3):
                value = sum(fixture_function(family, n//k) for k in indices if n % k == 0)
                current = sum(prefix[family][n//k] for k in indices)
                previous = sum(prefix[family][(n-1)//k] for k in indices)
                survivors = sum(n % k == 0 for k in indices)
                require(current-previous == value, 'Independent adjacent-sum identity failed.')
                expected['S'].append([n, left, family, value, value, current, previous,
                                      value, len(runs), survivors, len(runs)+1,
                                      len(runs), len(indices)])
                for index, (start, end, q) in enumerate(runs):
                    span = range(start, end+1)
                    divisors = [k for k in span if n % k == 0]
                    require(len(divisors) <= 1 and (not divisors or divisors[0] == end),
                            'Independent endpoint localization failed.')
                    block_value = sum(fixture_function(family, n//k) for k in divisors)
                    block_current = sum(prefix[family][n//k] for k in span)
                    block_previous = sum(prefix[family][(n-1)//k] for k in span)
                    require(block_current-block_previous == block_value,
                            'Independent block difference failed.')
                    expected['B'].append([n, left, family, index, start, end, q,
                                          int(bool(divisors)), block_value, block_value,
                                          block_current, block_previous, block_value])
    for n in range(1, 65):
        for k in range(n+3):
            q = n//k if k else 0
            previous = (n-1)//k if k else 0
            divides = int(k > 0 and n % k == 0)
            require(q == previous+divides, 'Independent floor increment failed.')
            expected['A'].append([n, k, q, previous, divides, q-previous, 1])
    reference_ns = perf_counter_ns()-begin
    begin = perf_counter_ns()
    for tag in groups:
        require(len(groups[tag]) == len(expected[tag]), 'Coverage changed: '+tag)
        for index, (actual, reference) in enumerate(zip(groups[tag], expected[tag])):
            require(actual == reference, ('Mismatch', tag, index, actual, reference))
    comparison_ns = perf_counter_ns()-begin
    for name, digest in hashes.items():
        require(sha(root/name) == digest, 'Source changed during verification: '+name)
    metadata = {
        'author': 'Dom the Developer',
        'origin': 'Actual stdout from fresh Lean 4.19.0 elaboration and execution',
        'summary_fields': ['n', 'left', 'family', 'endpoint_value', 'direct_divisor_sum',
                           'current_prefix_sum', 'previous_prefix_sum', 'adjacent_difference',
                           'guard_tests', 'function_evaluations', 'fold_calls',
                           'block_count', 'original_index_count'],
        'block_fields': ['n', 'initial_left', 'family', 'block_index', 'left', 'right',
                         'quotient', 'guard', 'endpoint_contribution', 'direct_divisor_sum',
                         'current_prefix_sum', 'previous_prefix_sum', 'adjacent_difference'],
        'arithmetic_fields': ['n', 'k', 'current_quotient', 'previous_quotient',
                              'divides', 'quotient_difference', 'increment_identity_equal'],
        'function_families': {'0': 'constant one', '1': 'identity q',
                              '2': '(q*q+3*q+1) modulo 17'},
    }
    # One row per line keeps complete traces readable without expanding every scalar.
    text = json.dumps(metadata, indent=2)[:-2] + ',\n  "groups": {\n'
    text += ',\n'.join('    '+json.dumps(tag)+': [\n'+
                       ',\n'.join('      '+json.dumps(row, separators=(',', ':')) for row in rows)+
                       '\n    ]' for tag, rows in groups.items())
    text += '\n  }\n}\n'
    require(json.loads(text)['groups'] == groups, 'Trace serialization failed.')
    (root/'adjacent-values.json').write_text(text)
    (root/'adjacent-theorems.tsv').write_text('theorem\taxioms\n'+''.join(
        row['name']+'\t'+', '.join(row['axioms'])+'\n' for row in theorem_rows))
    elapsed = perf_counter_ns()-started
    receipt = {
        'author': 'Dom the Developer', 'status': 'passed_with_declared_scope',
        'created_at_utc': created, 'lean_version': version,
        'warnings_as_errors': True, 'fresh_isolated_import_directory': True,
        'new_theorem_count': len(theorem_rows), 'unchanged_dependency_theorem_count': dependency_count,
        'proof_imports': ['QuotientBlocks', 'Std through the unchanged dependency'],
        'audited_theorems': theorem_rows, 'allowed_axioms': sorted(axioms),
        'classical_choice_scope': 'Adjacent-floor and increment lemmas inherit standard Classical.choice through Std Nat.succ_div. Endpoint localization, endpoint execution, and counter theorems do not require it. No custom axioms are declared.',
        'n_range_inclusive': [0, 64], 'initial_left_range': '1 through n+2, inclusive',
        'function_families': 3, 'grouped_sum_cases': len(groups['S']),
        'emitted_block_rows': len(groups['B']), 'adjacent_floor_cases': len(groups['A']),
        'zero_denominator_floor_cases': 64,
        'result_scalar_comparisons': 10*len(groups['S'])+9*len(groups['B'])+5*len(groups['A']),
        'comparison_scope': 'Three fixed nonnegative increment functions and their exact prefix sums, every n=0..64 and positive start through n+2. Complete emitted blocks and adjacent differences match independent termwise references. Floor cases use n=1..64 and k=0..n+2, with Lean natural division by zero equal to zero. Counts are correlated outputs, not independent trials; input coordinates and block indices are excluded.',
        'actual_endpoint_fold_totals': {
            'guard_tests': sum(row[8] for row in groups['S']),
            'surviving_function_evaluations': sum(row[9] for row in groups['S']),
            'fold_recursive_calls': sum(row[10] for row in groups['S']),
            'original_terms_accounted_for': sum(row[12] for row in groups['S']),
        },
        'counter_scope': 'Source-level counters for the actual second-pass endpointFold: one guard per supplied block, one supplied-function evaluation only when the endpoint survives, and one final call. The prior quotient-block construction, direct reference sums, prefix construction, trace output, bit costs, and allocations are outside these fold counters. The public endpoint routine first constructs the complete block list; this certificate does not identify it with the separate Python fused loop.',
        'stages': stages, 'reference_elapsed_ns': reference_ns,
        'comparison_elapsed_ns': comparison_ns, 'elapsed_before_receipt_assembly_ns': elapsed,
        'timing_scope': 'Includes source/dependency checks, version query, fresh dependency and proof compilation, probe elaboration/execution, parsing, independent references, comparisons, and audit/value/theorem writes. Excludes final receipt assembly/serialization/write. Nested stage durations are not additive totals. One correctness run, not a speed benchmark.',
        'source_sha256': hashes, 'values_sha256': sha(root/'adjacent-values.json'),
        'formal_scope': 'Exact adjacent-floor increment and divisor indicator; arbitrary nonnegative prefix-increment identity; unique possible divisor at each quotient-block endpoint; exact block collapse; actual endpoint-fold and full endpoint routine correctness; complete adjacent-prefix sum difference; exact guard/evaluation/call counters.',
        'not_formalized': ['The divisor-sum identity for Euler totient',
                           'A complete totient recursion or its memoization/cache representation',
                           'The separate Python fused implementation or an end-to-end refinement',
                           'Asymptotic work, storage, or bit-complexity bounds',
                           'Cryptographic-size evaluation or a recovery procedure'],
        'factor_recovery_trials': 0, 'cryptographic_size_evaluations': 0,
    }
    (root/'adjacent-verification.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps({key: receipt[key] for key in (
        'status', 'new_theorem_count', 'unchanged_dependency_theorem_count',
        'grouped_sum_cases', 'emitted_block_rows', 'adjacent_floor_cases',
        'result_scalar_comparisons', 'actual_endpoint_fold_totals',
        'elapsed_before_receipt_assembly_ns')}, indent=2))


if __name__ == '__main__':
    main()
