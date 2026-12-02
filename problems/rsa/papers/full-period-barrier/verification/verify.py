#!/usr/bin/env python3
"""Replay the standalone kernel audit and fixed aggregate comparisons.

All arithmetic controls use fixed noncryptographic inputs. The script accepts
no target modulus or factor-recovery task. The standalone proof uses Std only.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
MODULI = (1, 3, 5, 9, 15, 21, 25, 27, 35, 45, 49, 63, 101)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default=shutil.which('lean'))
    args = parser.parse_args()
    if not args.lean:
        parser.error('Install the pinned Lean toolchain or pass --lean /path/to/lean')
    lean = str(Path(args.lean).resolve())
    version = subprocess.run([lean, '--version'], check=True, capture_output=True,
                             text=True, timeout=30).stdout.strip()
    if 'version 4.19.0' not in version:
        raise RuntimeError('Expected Lean 4.19.0; observed ' + version)
    source_path = ROOT / 'lean/FullPeriodBarrier.lean'
    source = source_path.read_text()
    expected = re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$', source, re.M)
    declarations = re.findall(r'^theorem\s+([A-Za-z0-9_]+)', source, re.M)
    if len(set(expected)) != len(expected):
        raise RuntimeError('Duplicate theorem audit name')
    if sorted(name.rsplit('.', 1)[-1] for name in expected) != sorted(declarations):
        raise RuntimeError('The theorem declarations and axiom audits do not match')
    cases = [(d, x) for d in MODULI for x in range(d)]
    independent_counts = [sum((x*x-y*y-1) % d == 0 for y in range(d)) for d, x in cases]
    inputs = ', '.join(f'({d}, {x})' for d, x in cases)
    probe_source = ('import FullPeriodBarrier\nopen CertifiedSieve\n'
                    'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
                    'def inputs : List (Nat × Nat) := [' + inputs + ']\n'
                    '#eval inputs.map (fun z => AggregatePeriod.aggregateCount z.1 z.2)\n')
    with tempfile.TemporaryDirectory(prefix='full-period-proof-') as temporary:
        directory = Path(temporary)
        environment = dict(os.environ, LEAN_PATH=str(directory))
        compiled = subprocess.run([lean, '-DwarningAsError=true', '-o',
                                   str(directory / 'FullPeriodBarrier.olean'), str(source_path)],
                                  cwd=source_path.parent, env=environment,
                                  capture_output=True, text=True, timeout=180)
        transcript = compiled.stdout + compiled.stderr
        (ROOT / 'verification/lean-audit.txt').write_text(transcript)
        if compiled.returncode:
            raise RuntimeError('Standalone Lean build failed; see verification/lean-audit.txt')
        if any(term in transcript for term in ('sorryAx', 'Lean.trustCompiler', 'Lean.ofReduce')):
            raise RuntimeError('A forbidden proof dependency was observed')
        observed = {}
        pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        for match in re.finditer(pattern, transcript):
            axioms = [name.strip() for name in (match.group(2) or '').split(',') if name.strip()]
            if set(axioms) - ALLOWED_AXIOMS:
                raise RuntimeError('Unexpected axiom dependency for ' + match.group(1))
            observed[match.group(1)] = axioms
        if set(observed) != set(expected):
            raise RuntimeError('The kernel audit output does not cover every expected theorem')
        probe = directory / 'Probe.lean'
        probe.write_text(probe_source)
        evaluated = subprocess.run([lean, '-DwarningAsError=true', str(probe)],
                                   cwd=directory, env=environment, text=True,
                                   capture_output=True, timeout=120)
        if evaluated.returncode:
            raise RuntimeError('Actual Lean comparison failed:\n' + evaluated.stdout + evaluated.stderr)
        lean_counts = json.loads(evaluated.stdout)
        if len(lean_counts) != len(cases):
            raise RuntimeError('Unexpected number of Lean comparison outputs')
        for (d, x), actual, reference in zip(cases, lean_counts, independent_counts):
            if type(actual) is not int or actual != reference:
                raise AssertionError(f'Aggregate comparison differs at D={d}, x={x}')
    control = subprocess.run([sys.executable, str(ROOT / 'verification/verify_aggregate.py')],
                             cwd=ROOT, text=True, capture_output=True, timeout=120)
    (ROOT / 'verification/aggregate-run.txt').write_text(control.stdout + control.stderr)
    if control.returncode:
        raise RuntimeError('Bounded aggregate controls failed; see verification/aggregate-run.txt')
    control_path = ROOT / 'verification/aggregate-checks.json'
    if not control_path.exists():
        raise RuntimeError('The bounded control report was not generated')
    report = {
        'status': 'verified_with_declared_scope',
        'created_at_utc': datetime.now(timezone.utc).isoformat(),
        'lean_version': version,
        'lean_library': 'Std only; all required source is present in the standalone file',
        'standalone_theorems': len(expected),
        'theorems_without_axioms': sum(not axioms for axioms in observed.values()),
        'axioms_used': sorted({axiom for axioms in observed.values() for axiom in axioms}),
        'all_theorems_audited': True,
        'warnings_as_errors': True,
        'actual_lean_scalar_comparisons': len(cases),
        'actual_lean_output_batches': 1,
        'comparison_moduli': list(MODULI),
        'largest_comparison_modulus': max(MODULI),
        'comparison_count_note': 'Each complete aggregate value is one scalar comparison. '
                                 'The batch container, summands and parity consequences are not counted again.',
        'bounded_control_report': 'aggregate-checks.json',
        'source_sha256': {
            'lean/FullPeriodBarrier.lean': digest(source_path),
            'lean/lean-toolchain': digest(ROOT / 'lean/lean-toolchain'),
            'verification/verify.py': digest(Path(__file__)),
            'verification/verify_aggregate.py': digest(ROOT / 'verification/verify_aggregate.py'),
            'verification/source-modules.json': digest(ROOT / 'verification/source-modules.json'),
        },
        'lean_probe_sha256': sha256(probe_source.encode()).hexdigest(),
        'lean_output_sha256': sha256(evaluated.stdout.encode()).hexdigest(),
        'bounded_control_report_sha256': digest(control_path),
        'formal_scope': 'Polynomial content and period obstructions; exact root-indicator and '
                        'correction periods; shifted-collision accounting; aggregate parity and '
                        'periods; checked prepared bulk plans, cache bounds, declared source-evaluation '
                        'counts and table lengths; a telescoping counterexample to a general summation lower bound.',
        'not_formalized_here': ['The finite-cardinality collision/totient bijection',
                               'A total arithmetic bit-cost model',
                               'A faster exact evaluator for the total collision count',
                               'A general factoring or summation-complexity lower bound'],
    }
    (ROOT / 'verification/verification.json').write_text(json.dumps(report, indent=2) + '\n')
    lines = ['theorem\taxiom_dependencies']
    lines.extend(name + '\t' + (','.join(observed[name]) or '(none)') for name in sorted(observed))
    (ROOT / 'verification/theorems.tsv').write_text('\n'.join(lines) + '\n')
    print(json.dumps({key: report[key] for key in ('status', 'standalone_theorems',
                     'theorems_without_axioms', 'actual_lean_scalar_comparisons',
                     'largest_comparison_modulus')}, indent=2))


if __name__ == '__main__':
    main()
