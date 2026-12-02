#!/usr/bin/env python3
"""Reproduce fixed bounded Lean binary-split checks. By Dom the Developer.

Only the Lean executable is configurable. No factor-recovery interface exists.
"""
import argparse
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default=shutil.which('lean'))
    args = parser.parse_args()
    require(bool(args.lean), 'Specify Lean 4.19.0 using --lean.')
    lean = str(Path(args.lean).resolve())
    root = Path(__file__).resolve().parent
    started = datetime.now(timezone.utc).isoformat()
    start = perf_counter_ns()
    sources = ['SquareHistogram.lean', 'CollisionProfile.lean', 'BinarySplit.lean',
               'BinaryProbe.lean', 'compare_binary.py']
    hashes = {name: sha(root / name) for name in sources}
    require(hashes['SquareHistogram.lean'] == 'b7e4bb41ea475e0ca933c03e02620ee623e446643d64185ea0b1eb508472da01', 'Dependency changed.')
    require(hashes['CollisionProfile.lean'] == '6a54215cc7a5017672f5033851157f9f25a70224babf22770627662656575aa2', 'Dependency changed.')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    require('version 4.19.0,' in version, 'Wrong Lean version.')
    stages, all_theorems = [], []
    with tempfile.TemporaryDirectory(prefix='binary-check-') as temporary:
        tmp = Path(temporary)
        env = dict(os.environ, LEAN_PATH=str(tmp))
        for module, count in [('SquareHistogram', 27), ('CollisionProfile', 25), ('BinarySplit', 24)]:
            t = perf_counter_ns()
            result = subprocess.run([lean, '-DwarningAsError=true', '-o', str(tmp / (module + '.olean')), module + '.lean'], cwd=root, env=env, text=True, capture_output=True, timeout=60)
            elapsed = perf_counter_ns() - t
            log = result.stdout + result.stderr
            (root / (module + '-audit.txt')).write_text(log)
            require(result.returncode == 0, module + ' failed: ' + log)
            audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
            declarations = re.findall(r'^theorem\s+(\w+)', (root / (module + '.lean')).read_text(), re.M)
            expected = {'CertifiedCollision.' + module + '.' + name for name in declarations}
            require(len(audits) == count == len(expected), 'Wrong theorem count for ' + module)
            require({name for name, _ in audits} == expected, 'Audit does not cover each theorem exactly once.')
            axioms = {a.strip() for _, row in audits for a in row.split(',') if a.strip()}
            require(axioms <= {'propext', 'Quot.sound'}, 'Unexpected axiom: ' + repr(axioms))
            all_theorems.extend({'name': name, 'axioms': [a.strip() for a in row.split(',') if a.strip()]} for name, row in audits)
            stages.append({'stage': 'compile_' + module, 'exit_code': result.returncode, 'elapsed_ns': elapsed, 'audited_theorems': count, 'axioms': sorted(axioms)})
        t = perf_counter_ns()
        result = subprocess.run([lean, '-DwarningAsError=true', '--run', 'BinaryProbe.lean'], cwd=root, env=env, text=True, capture_output=True, timeout=60)
        stages.append({'stage': 'execute_binary_probe', 'exit_code': result.returncode, 'elapsed_ns': perf_counter_ns() - t})
        require(result.returncode == 0 and not result.stderr.strip(), 'Probe failed: ' + result.stdout + result.stderr)
    groups = {'C': [], 'R': [], 'P': [], 'D': []}
    for line in result.stdout.splitlines():
        items = line.split()
        require(items and items[0] in groups, 'Unexpected output row.')
        groups[items[0]].append(list(map(int, items[1:])))
    expected_c = [(n, h) for n in range(1, 33) for h in list(range(n)) + [n, 2*n+1]]
    require([(r[0], r[1]) for r in groups['C']] == expected_c, 'Collision input coverage changed.')
    require([(r[0], r[1]) for r in groups['R']] == [(m, n) for m in range(13) for n in range(13)], 'Rectangle input coverage changed.')
    require([r[0] for r in groups['P']] == list(range(65)), 'Parity input coverage changed.')
    require([r[0] for r in groups['D']] == list(range(6)), 'Duplicate-child input coverage changed.')
    reference_start = perf_counter_ns()
    profiles = {}
    for n in range(1, 33):
        profile = [0] * n
        for x in range(n):
            for y in range(n):
                profile[(x*x-y*y) % n] += 1
        profiles[n] = profile
    reference_ns = perf_counter_ns() - reference_start
    compare_start = perf_counter_ns()
    for row in groups['C']:
        require(len(row) == 8, 'Malformed collision row.')
        n, h, bits, binary, leaves, padded, four, direct = row
        require(bits == (n-1).bit_length(), 'Wrong covering bit extent.')
        expected = profiles[n][h % n]
        require(binary == padded == four == direct == expected, ('Collision count mismatch', n, h))
        require(leaves == 4**bits, ('Leaf counter mismatch', n, h))
    for row in groups['R']:
        require(len(row) == 4, 'Malformed rectangle row.')
        m, n, direct, split = row
        expected = sum((x+1)*(y+2) % 7 for x in range(m) for y in range(n))
        require(direct == split == expected, ('Rectangle mismatch', m, n))
    for row in groups['P']:
        require(len(row) == 3, 'Malformed parity row.')
        n, direct, split = row
        expected = sum((i*i+3*i+1) % 11 for i in range(n))
        require(direct == split == expected, ('Parity mismatch', n))
    for row in groups['D']:
        require(len(row) == 3, 'Malformed duplicate row.')
        depth, direct, doubled = row
        expected = sum((i//2+3) % 7 for i in range(2**(depth+1)))
        require(direct == doubled == expected, ('Duplicate child mismatch', depth))
    comparison_ns = perf_counter_ns() - compare_start
    for name, digest in hashes.items():
        require(sha(root / name) == digest, 'Source changed during run: ' + name)
    values = {'author': 'Dom the Developer', 'origin': 'Actual stdout from freshly compiled Lean execution', 'collision_row_fields': ['N', 'h', 'bits', 'binary_count', 'leaf_evaluations', 'padded_count', 'four_parity_count', 'direct_lean_count'], 'rectangle_row_fields': ['width', 'height', 'direct_sum', 'four_parity_sum'], 'parity_row_fields': ['extent', 'direct_sum', 'parity_sum'], 'duplicate_row_fields': ['depth', 'binary_sum', 'twice_child_sum'], 'groups': groups}
    (root / 'binary-values.json').write_text(json.dumps(values, indent=2) + '\n')
    (root / 'theorems.tsv').write_text('theorem\taxioms\n' + ''.join(r['name'] + '\t' + ', '.join(r['axioms']) + '\n' for r in all_theorems if r['name'].startswith('CertifiedCollision.BinarySplit.')))
    elapsed = perf_counter_ns() - start
    receipt = {'author': 'Dom the Developer', 'status': 'passed_with_declared_scope', 'created_at_utc': started, 'lean_version': version, 'warnings_as_errors': True, 'fresh_isolated_import_directory': True, 'new_theorems': 24, 'dependency_theorems': 52, 'audited_theorems': all_theorems,
               'collision_distinct_moduli': 32, 'collision_distinct_input_pairs': len(expected_c), 'collision_canonical_inputs': sum(range(1,33)), 'collision_additional_noncanonical_inputs': 64, 'collision_distinct_cyclic_classes': sum(range(1,33)), 'collision_count_scalar_comparisons': 4*len(expected_c), 'leaf_counter_scalar_comparisons': len(expected_c), 'rectangle_inputs': 169, 'rectangle_scalar_comparisons': 338, 'parity_inputs': 65, 'parity_scalar_comparisons': 130, 'duplicate_child_inputs': 6, 'duplicate_child_scalar_comparisons': 12, 'actual_lean_scalar_comparisons_total': 5*len(expected_c)+338+130+12,
               'comparison_scope': '592 distinct collision (N,h) pairs include 528 cyclic classes and 64 extra inputs repeating classes. Four count constructions and a leaf counter are compared per pair. Auxiliary input families check weighted sums. Scalar outputs are not independent sampled cases; identifiers and covering-bit metadata are excluded.',
               'reference_pair_visits': sum(n*n for n in range(1,33)), 'reference_elapsed_ns': reference_ns, 'comparison_elapsed_ns': comparison_ns, 'stages': stages, 'elapsed_before_receipt_assembly_ns': elapsed, 'timing_scope': 'Includes version check, fresh compilation, execution, independent references, comparisons, audit/value/theorem file writes and hash checks; excludes receipt assembly/serialization/write. Nested stages are not additive to the total.',
               'source_sha256': hashes, 'values_sha256': sha(root / 'binary-values.json'), 'factor_recovery_trials': 0, 'cryptographic_size_evaluations': 0,
               'formal_scope': 'Exact weighted parity splits, all four parity rectangle bounds, range-guard padding, binary cofactoring semantics, duplicate-child multiplicity, actual quaternary recursion correctness and 4^bits leaf count, and agreement with the direct shifted collision count.',
               'not_formalized': ['The Python decision-diagram constructor or hash-consing refinement', 'A compact bound on intermediate state count', 'Matrix-rank or graph-width theorems', 'A polynomial bit-complexity bound', 'A fast cryptographic-size evaluator']}
    (root / 'binary-verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({k:receipt[k] for k in ['status','new_theorems','dependency_theorems','collision_distinct_input_pairs','collision_distinct_cyclic_classes','rectangle_inputs','parity_inputs','duplicate_child_inputs','actual_lean_scalar_comparisons_total','elapsed_before_receipt_assembly_ns']}, indent=2))


if __name__ == '__main__':
    main()
