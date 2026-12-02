#!/usr/bin/env python3
"""Frozen Std-only compilation, public-axiom audit, and Lake build.

By Dom the Developer. Run from any directory with the pinned Lean binary.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
RSA = HERE.parents[2]
FORMAL = RSA / 'artifacts/reverse-route-speed/formal'
FROZEN = {
    'DifferenceSquares': ('11840f825a1f5feb8b14450bc2916cfb5e64d14ede7bc7550892ff77513545e3', 15),
    'AffineScan': ('1b0bdad8f7cd0172c8d37556e2c254b6c47d3c91fd221caf36c7d0893b5e68cb', 6),
}
AGGREGATE_SHA = '0daf1e18f30b16c1798ffcfc1127bd3747f3d95632df55ae1bc61528e3a7bb10'
COMPONENT_SHA = '35012bb62bbf4d9abb0ceb390acb747ca6096de1a2cddbdc9cb8385bdd62c49e'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def clean_source(text):
    """Remove Lean line/nested block comments; these frozen sources have no strings."""
    out = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif not depth and text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        else:
            if not depth or text[i] == '\n':
                out.append(text[i] if not depth else '\n')
            i += 1
    if depth:
        raise AssertionError('Unterminated block comment')
    return ''.join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', required=True, type=Path)
    args = parser.parse_args()
    lean = args.lean.resolve()
    lake = lean.with_name('lake')
    assert lean.is_file() and lake.is_file(), 'Supply the complete Lean 4.35.0 toolchain'
    build = HERE / '.lake/verification'
    logs = FORMAL / 'lean-logs'
    build.mkdir(parents=True, exist_ok=True)
    logs.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(build))
    env['PATH'] = str(lean.parent) + os.pathsep + env.get('PATH', '')
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    assert 'version 4.35.0' in version, version
    assert sha(FORMAL / 'component-verification.json') == COMPONENT_SHA

    def run(command, label, *, normal_lake=False):
        call_env = dict(env)
        if normal_lake:
            call_env.pop('LEAN_PATH', None)
        start = time.perf_counter()
        completed = subprocess.run(command, cwd=HERE, env=call_env,
                                   capture_output=True, text=True)
        output = completed.stdout + completed.stderr
        (logs / (label + '.log')).write_text(output)
        assert completed.returncode == 0, output
        assert 'warning:' not in output, output
        return output, time.perf_counter() - start

    modules = []
    names = []
    for module, (expected, count) in FROZEN.items():
        source = HERE / (module + '.lean')
        assert sha(source) == expected, f'Source changed: {source}'
        text = clean_source(source.read_text())
        assert re.findall(r'^import\s+(\w+)\s*$', text, re.M) == ['Std']
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|bv_decide)\b', text)
        namespace = re.findall(r'^namespace\s+([\w.]+)\s*$', text, re.M)
        assert namespace == ['ReverseRoutes.' + module]
        declarations = re.findall(r'^theorem\s+(\w+)\b', text, re.M)
        assert len(declarations) == count
        public = [namespace[0] + '.' + name for name in declarations]
        names.extend(public)
        _, elapsed = run([str(lean), '-o', str(build / (module + '.olean')),
                          str(source)], module)
        modules.append(dict(module=module, source_path=str(source.relative_to(RSA)),
                            source_sha256=expected, public_theorems=public,
                            theorem_declarations=count, exit_code=0,
                            warning_count=0, elapsed_seconds=elapsed))

    aggregate = HERE / 'ReverseRouteSpeed.lean'
    assert sha(aggregate) == AGGREGATE_SHA
    assert re.findall(r'^import\s+(\w+)\s*$', aggregate.read_text(), re.M) == list(FROZEN)
    _, elapsed = run([str(lean), '-o', str(build / 'ReverseRouteSpeed.olean'),
                      str(aggregate)], 'ReverseRouteSpeed')
    modules.append(dict(module='ReverseRouteSpeed', source_path=str(aggregate.relative_to(RSA)),
                        source_sha256=AGGREGATE_SHA, public_theorems=[],
                        theorem_declarations=0, exit_code=0, warning_count=0,
                        elapsed_seconds=elapsed))

    audit = HERE / 'Audit.lean'
    audit.write_text('\n'.join(['import ReverseRouteSpeed', ''] +
                              ['#print axioms ' + n for n in names]) + '\n')
    output, audit_elapsed = run([str(lean), str(audit)], 'Audit')
    records = []
    for name in names:
        dep = re.search(re.escape("'" + name + "'") +
                        r' depends on axioms: \[([^]]*)\]', output)
        none = "'" + name + "' does not depend on any axioms"
        assert dep or none in output, f'Missing audit: {name}'
        axioms = [] if not dep else [x.strip() for x in dep.group(1).split(',') if x.strip()]
        assert set(axioms) <= ALLOWED, (name, axioms)
        records.append(dict(theorem=name, axioms=axioms))
    assert len(names) == len(set(names)) == len(records) == 21

    lake_output, lake_elapsed = run([str(lake), 'build'], 'lake-build', normal_lake=True)
    job_match = re.search(r'Build completed successfully \((\d+) jobs?\)', lake_output)
    for module, (expected, _) in FROZEN.items():
        assert sha(HERE / (module + '.lean')) == expected
    assert sha(aggregate) == AGGREGATE_SHA
    assert sha(FORMAL / 'component-verification.json') == COMPONENT_SHA

    result = dict(public_byline='Dom the Developer', compiler=version,
                  all_compiled=True, clean_source_build=True, std_only=True,
                  reused_dependency_modules=[], modules=modules,
                  public_theorem_count=len(names), theorem_declaration_count=len(names),
                  public_axiom_audit_count=len(records), source_warning_count=0,
                  no_unproved_placeholders=True, allowed_axioms=sorted(ALLOWED),
                  audits=records, axiom_audit_elapsed_seconds=audit_elapsed,
                  normal_lake_build=dict(exit_code=0, warning_count=0,
                                         jobs=int(job_match.group(1)) if job_match else None,
                                         elapsed_seconds=lake_elapsed),
                  audit_source_sha256=sha(audit), verifier_sha256=sha(Path(__file__)),
                  lakefile_sha256=sha(HERE / 'lakefile.toml'),
                  toolchain_sha256=sha(HERE / 'lean-toolchain'),
                  lake_manifest_sha256=sha(HERE / 'lake-manifest.json'),
                  component_receipt_sha256=COMPONENT_SHA,
                  scope=['Exact integer arithmetic certificates and local update identities.',
                         'No formal proof of a complete search loop, bit-cost bound, or polynomial global selector.',
                         'No primality claim; nontriviality requires the stated factor lower bound.'])
    (FORMAL / 'lean-verification.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(dict(all_compiled=True, public_theorems=len(names),
                          public_axiom_audits=len(records), warnings=0,
                          normal_lake_build=result['normal_lake_build'])))


if __name__ == '__main__':
    main()
