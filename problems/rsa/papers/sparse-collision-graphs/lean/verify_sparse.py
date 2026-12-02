#!/usr/bin/env python3
"""Freshly compile and check a fixed sparse-prefix fixture. By Dom the Developer.

Only the Lean executable is configurable. There is no target, modulus, word-list,
factor-recovery, or benchmark-size command-line option.
"""
import argparse
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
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


def fixtures():
    """Construct the fixed inputs independently of Lean or any trie routine."""
    cases = []
    for family in range(6):
        for depth in range(9):
            extent = 1 << depth
            if family == 0:
                entries = []
            elif family == 1:
                entries = [(extent - 1, 7)]
            elif family == 2:
                entries = [(code, (3 * code + 1) % 7) for code in range(extent)]
            elif family == 3:
                entries = [(code, (code + 2) % 5) for code in range(extent)
                           if (code * code + 3 * code + 1) % 11 < 2]
            elif family == 4:
                entries = [(0, 2), (0, 5), (extent - 1, 0),
                           (extent - 1, 3), (2 * extent - 1, 7)]
            elif depth == 0:
                entries = [(0, 2), (0, 2)]
            else:
                entries = [(2 * code + bit, 1 + code % 3)
                           for code in range(1 << (depth - 1))
                           if (code * code + 1) % 5 <= 1 for bit in (0, 1)]
            cases.append({'id': len(cases), 'family': family, 'parameter': depth,
                          'depth': depth, 'entries': entries})
    for n in range(1, 16, 2):
        bits = (n - 1).bit_length()
        accepted = [(x, y) for x in range(n) for y in range(n)
                    if (x * x - y * y - 1) % n == 0]
        for weighted in (False, True):
            entries = [(x + (y << bits), 1 + (x + 2 * y) % 5 if weighted else 1)
                       for x, y in accepted]
            cases.append({'id': len(cases), 'family': 7 if weighted else 6,
                          'parameter': n, 'depth': 2 * bits, 'entries': entries})
    return cases


def prefix_maps(entries, depth):
    """Modulo-based reference maps, retaining occupied keys of weight zero."""
    maps = []
    for level in range(depth + 1):
        sums = defaultdict(int)
        for code, weight in entries:
            sums[code % (1 << level)] += weight
        maps.append(dict(sums))
    return maps


def child_signature(entries, depth, bit):
    sums = defaultdict(int)
    for code, weight in entries:
        if code % 2 == bit:
            sums[(code // 2) % (1 << (depth - 1))] += weight
    return dict(sums)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default=shutil.which('lean'))
    args = parser.parse_args()
    require(bool(args.lean), 'Specify Lean 4.19.0 using --lean.')
    lean = str(Path(args.lean).resolve())
    root = Path(__file__).resolve().parent
    started_at = datetime.now(timezone.utc).isoformat()
    started = perf_counter_ns()
    source_names = ['SparsePrefix.lean', 'SparseProbe.lean', 'verify_sparse.py',
                    'lean-toolchain']
    hashes = {name: sha(root / name) for name in source_names}
    source = (root / 'SparsePrefix.lean').read_text()
    require(re.findall(r'^import\s+(\S+)', source, re.M) == ['Std'],
            'Unexpected proof-module dependency.')
    require(not re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe)\b', source),
            'Forbidden proof escape or custom axiom.')
    expected_theorems = {'CertifiedCollision.SparsePrefix.' + name
                         for name in re.findall(r'^theorem\s+(\w+)', source, re.M)}
    require(len(expected_theorems) == 24, 'The proof theorem inventory changed.')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    require('version 4.19.0,' in version, 'Wrong Lean version.')
    stages = []
    with tempfile.TemporaryDirectory(prefix='sparse-prefix-check-') as directory:
        temporary = Path(directory)
        environment = dict(os.environ, LEAN_PATH=str(temporary))
        begin = perf_counter_ns()
        compiled = subprocess.run(
            [lean, '-DwarningAsError=true', '-o', str(temporary / 'SparsePrefix.olean'),
             'SparsePrefix.lean'], cwd=root, env=environment, text=True,
            capture_output=True, timeout=60)
        stages.append({'stage': 'fresh_compile_and_axiom_audit',
                       'elapsed_ns': perf_counter_ns() - begin,
                       'exit_code': compiled.returncode})
        audit_log = compiled.stdout + compiled.stderr
        (root / 'SparsePrefix-audit.txt').write_text(audit_log)
        require(compiled.returncode == 0, 'Proof compilation failed: ' + audit_log)
        audits = re.findall(
            r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
            audit_log, re.M)
        require(len(audits) == len(expected_theorems)
                and {name for name, _ in audits} == expected_theorems,
                'The axiom audit must cover each theorem exactly once.')
        theorem_rows = [{'name': name, 'axioms': [item.strip() for item in axioms.split(',')
                                                 if item.strip()]}
                        for name, axioms in audits]
        axioms = {item for row in theorem_rows for item in row['axioms']}
        require(axioms <= {'propext', 'Quot.sound'}, 'Unapproved axiom: ' + repr(axioms))
        begin = perf_counter_ns()
        executed = subprocess.run(
            [lean, '-DwarningAsError=true', '--run', 'SparseProbe.lean'],
            cwd=root, env=environment, text=True, capture_output=True, timeout=60)
        stages.append({'stage': 'fresh_elaborate_and_execute_fixed_probe',
                       'elapsed_ns': perf_counter_ns() - begin,
                       'exit_code': executed.returncode})
        require(executed.returncode == 0 and not executed.stderr.strip(),
                'Probe failed: ' + executed.stdout + executed.stderr)
    groups = {tag: [] for tag in ('S', 'E', 'B', 'W', 'Q')}
    field_counts = {'S': 15, 'E': 4, 'B': 4, 'W': 4, 'Q': 6}
    for line in executed.stdout.splitlines():
        fields = line.split()
        require(bool(fields) and fields[0] in groups, 'Unexpected probe output.')
        row = list(map(int, fields[1:]))
        require(len(row) == field_counts[fields[0]], 'Malformed output row.')
        require(all(value >= 0 for value in row), 'A natural-number output was negative.')
        groups[fields[0]].append(row)
    begin = perf_counter_ns()
    cases = fixtures()
    require(len(cases) == 70, 'Fixed fixture count changed.')
    expected_entries = [[case['id'], index, code, weight]
                        for case in cases for index, (code, weight) in enumerate(case['entries'])]
    require(groups['E'] == expected_entries, 'Actual Lean input lists differ from fixed fixtures.')
    expected_case_keys = [[case['id'], case['family'], case['parameter'], case['depth'],
                           len(case['entries'])] for case in cases]
    require([row[:5] for row in groups['S']] == expected_case_keys,
            'Case coverage, order, depth, or multiplicity changed.')
    expected_width_keys = [[case['id'], level] for case in cases
                           for level in range(case['depth'] + 1)]
    expected_query_keys = [[case['id'], level, code] for case in cases
                           for level in range(case['depth'] + 1)
                           for code in range(1 << level)]
    require([row[:2] for row in groups['W']] == expected_width_keys,
            'Width-level coverage changed.')
    require([row[:3] for row in groups['Q']] == expected_query_keys,
            'Prefix coverage changed.')
    expected_branch_ids = [case['id'] for case in cases if case['depth'] and case['entries']]
    require([row[0] for row in groups['B']] == expected_branch_ids,
            'Root branch coverage changed.')
    reference_maps = {case['id']: prefix_maps(case['entries'], case['depth']) for case in cases}
    reference_ns = perf_counter_ns() - begin
    begin = perf_counter_ns()
    for row, case in zip(groups['S'], cases):
        case_id, _, _, depth, count, mass, direct, dense, bit_visits, terminals, additions, branches, calls, occupied, budget = row
        maps = reference_maps[case_id]
        expected_weight = sum(weight for _, weight in case['entries'])
        expected_branches = sum(len(level) for level in maps[:-1])
        expected_occupied = sum(len(level) for level in maps)
        expected_budget = sum(min(1 << level, count) for level in range(depth + 1))
        require(mass == direct == dense == expected_weight, ('Weight mismatch', case_id))
        require(bit_visits == depth * count, ('Bit classifications mismatch', case_id))
        require(terminals == count, ('Terminal additions mismatch', case_id))
        require(additions == branches == expected_branches, ('Branch additions mismatch', case_id))
        require(calls == 2 * expected_branches + 1, ('Sparse call counter mismatch', case_id))
        require(occupied == expected_occupied <= budget == expected_budget,
                ('Occupied prefix bound mismatch', case_id))
    for case_id, level, actual, budget in groups['W']:
        require(actual == len(reference_maps[case_id][level]), ('Width mismatch', case_id, level))
        require(actual <= budget == min(1 << level, len(cases[case_id]['entries'])),
                ('Level bound mismatch', case_id, level))
    for case_id, level, code, actual, matched, modular in groups['Q']:
        expected = reference_maps[case_id][level].get(code, 0)
        require(actual == matched == modular == expected,
                ('Prefix weighted count mismatch', case_id, level, code))
    paired_cases = 0
    for case_id, low_weight, high_weight, equal_flag in groups['B']:
        case = cases[case_id]
        entries, depth = case['entries'], case['depth']
        low = child_signature(entries, depth, 0)
        high = child_signature(entries, depth, 1)
        require(low_weight == sum(low.values()) and high_weight == sum(high.values()),
                ('Child weight mismatch', case_id))
        require(equal_flag == int(low == high), ('Child equality mismatch', case_id))
        if case['family'] == 5:
            require(equal_flag == 1 and groups['S'][case_id][5] == 2 * low_weight,
                    ('Equal-child multiplicity was lost', case_id))
            paired_cases += 1
    require(paired_cases == 8, 'Paired equal-child coverage changed.')
    comparison_ns = perf_counter_ns() - begin
    for name, digest in hashes.items():
        require(sha(root / name) == digest, 'Source changed during verification: ' + name)
    values = {
        'author': 'Dom the Developer',
        'origin': 'Actual stdout from fresh Lean 4.19.0 elaboration and execution',
        'summary_fields': ['case_id', 'family', 'parameter', 'depth', 'entry_occurrences',
                           'trie_weight', 'direct_list_weight', 'dense_expansion_weight',
                           'bit_classifications', 'terminal_weight_additions', 'branch_weight_additions',
                           'branch_nodes', 'sparse_build_calls', 'occupied_nodes', 'prefix_node_bound'],
        'entry_fields': ['case_id', 'input_index', 'code', 'weight'],
        'branch_fields': ['case_id', 'low_child_weight', 'high_child_weight', 'children_structurally_equal'],
        'width_fields': ['case_id', 'level', 'occupied_width', 'min_power_two_and_input_length'],
        'query_fields': ['case_id', 'prefix_length', 'prefix_code', 'trie_query',
                         'direct_match_predicate', 'direct_modular_reference'],
        'families': {'0': 'empty', '1': 'singleton', '2': 'dense_weighted',
                     '3': 'sparse_weighted', '4': 'duplicates_zero_weight_and_code_alias',
                     '5': 'identical_children', '6': 'toy_collision_unit_weights',
                     '7': 'toy_collision_natural_weights'},
        'groups': groups,
    }
    (root / 'sparse-values.json').write_text(json.dumps(values, indent=2) + '\n')
    (root / 'theorems.tsv').write_text('theorem\taxioms\n' + ''.join(
        row['name'] + '\t' + ', '.join(row['axioms']) + '\n' for row in theorem_rows))
    total_scalar_checks = 10 * len(groups['S']) + 3 * len(groups['B']) + 2 * len(groups['W']) + 3 * len(groups['Q'])
    elapsed = perf_counter_ns() - started
    receipt = {
        'author': 'Dom the Developer', 'status': 'passed_with_declared_scope',
        'created_at_utc': started_at, 'lean_version': version,
        'warnings_as_errors': True, 'fresh_isolated_import_directory': True,
        'proof_imports': ['Std'], 'audited_theorems': theorem_rows,
        'allowed_axioms': sorted(axioms), 'new_theorem_count': len(theorem_rows),
        'fixed_cases': len(cases), 'toy_weighted_list_cases': 54,
        'collision_weighted_or_unweighted_cases': 16, 'collision_distinct_moduli': 8,
        'collision_moduli': list(range(1, 16, 2)), 'maximum_word_width': 8,
        'input_occurrences_checked': len(groups['E']),
        'case_summary_rows': len(groups['S']), 'root_branch_rows': len(groups['B']),
        'width_rows': len(groups['W']), 'prefix_query_rows': len(groups['Q']),
        'equal_child_multiplicity_cases': paired_cases,
        'result_scalar_comparisons': total_scalar_checks,
        'comparison_scope': '70 fixed lists, including 54 toy weighted-list cases and weighted/unweighted forms of eight toy collision inputs. Every input occurrence and every prefix through each input width is checked. Result scalars count correlated output comparisons, not independent trials; identifiers, input-list data, dimensions and inequality assertions are excluded.',
        'actual_instrumented_totals': {
            'bit_classifications': sum(row[8] for row in groups['S']),
            'terminal_weight_additions': sum(row[9] for row in groups['S']),
            'branch_weight_additions': sum(row[10] for row in groups['S']),
            'sparse_build_calls': sum(row[12] for row in groups['S']),
            'nonempty_trie_nodes': sum(row[13] for row in groups['S']),
        },
        'work_counter_scope': 'Counters describe the defined Lean source-level operations: one classification per partitioned occurrence, one weight addition per terminal occurrence, one cached-weight addition per nonempty internal node, and all build calls including empty stops. They do not count arithmetic bit complexity, allocations, recursion stack, instrumentation overhead, input generation, validation or Python graph work.',
        'independent_reference_prefix_record_visits': sum((case['depth'] + 1) * len(case['entries']) for case in cases),
        'independent_collision_reference_pair_visits': sum(n * n for n in range(1, 16, 2)),
        'lean_collision_fixture_pair_predicates_by_source_loop_count': 2 * sum(n * n for n in range(1, 16, 2)),
        'reference_elapsed_ns': reference_ns, 'comparison_elapsed_ns': comparison_ns,
        'stages': stages, 'elapsed_before_receipt_assembly_ns': elapsed,
        'timing_scope': 'Includes version check, fresh proof compilation, probe elaboration/execution, stdout parsing, fixed reference construction, comparisons, audit/value/theorem-file writes and source-hash checks. Excludes receipt assembly/serialization/write. Nested stage durations are not additive to the total. This is one correctness run, not a factor-recovery or speed benchmark.',
        'source_sha256': hashes, 'values_sha256': sha(root / 'sparse-values.json'),
        'formal_scope': 'Actual sparse list partition and weighted trie construction; exact cached prefix semantics for paths no longer than the selected word width; explicit input multiplicity; both child weights; exact k*d bit classifications, k terminal additions, branch-node additions and 2*branch_nodes+1 recursive calls; and actual nonempty-node bound sum(i=0..d) min(2^i,k).',
        'not_formalized': ['The Python sparse-prefix or hash-consing implementation',
                           'Number-theoretic unit parameterization or accepted-word generation',
                           'Deduplication or distinct-set cardinality',
                           'Cost of producing the supplied k-entry list',
                           'Total bit complexity, memory usage, or cryptographic-size evaluation'],
        'factor_recovery_trials': 0, 'cryptographic_size_evaluations': 0,
    }
    (root / 'sparse-verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({key: receipt[key] for key in (
        'status', 'new_theorem_count', 'fixed_cases', 'input_occurrences_checked',
        'prefix_query_rows', 'width_rows', 'result_scalar_comparisons',
        'actual_instrumented_totals', 'elapsed_before_receipt_assembly_ns')}, indent=2))


if __name__ == '__main__':
    main()
