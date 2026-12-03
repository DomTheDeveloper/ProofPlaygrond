#!/usr/bin/env python3
"""Freshly build the complete Master closure and audit its public theorem names.

By Dom the Developer. External pinned package caches are reused. No project
objects are reused. Run from any directory with explicit --lean, --packages,
and a new --build directory. For example:

  python3 audit/contraction-frontier/verify.py --lean /path/to/lean \
      --packages .lake/packages --build /tmp/contraction-frontier-fresh

The build directory must not exist. Every attempt and its diagnostics are
retained. This wrapper uses the unchanged, pinned check_master.py inventory
and compiler driver, then verifies the complete result and records hashes.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

sys.dont_write_bytecode = True
BASE_COMMIT = '068bcf66c51a61dde1c68c625c7887d2f08c9751'
COMPILER_SHA = 'bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
HELPER_SHA = 'a198b7e28abe7ec3c5386149a32b5777971c2e0bd6fa67a3d64ed152c5cfd96a'
PIN_HASHES = {
    'lean-toolchain': 'ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c',
    'lake-manifest.json': 'f1e73ee3d28ff4a0e85324baf022e1deecdb0ef4592abf93713a5b0e872ec077',
    'lakefile.toml': '143e12685400813ae48a98ab6e0a63ff5872e58be8b886335ecd051c19d4f2ea',
}
NEW = {'Research.Contraction' + name for name in
       ('Mixed', 'CapFrontier', 'Three', 'ThreeFull', 'RankBridge')}
EXTERNAL = {'Init', 'Std', 'Lean', 'Lake', 'Mathlib', 'Aesop', 'Batteries',
            'Qq', 'ProofWidgets', 'Plausible', 'LeanSearchClient', 'ImportGraph', 'Cli'}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = (r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b|'
             r'Lean\.(trustCompiler|ofReduceBool|ofReduce)\b|debug\.skipKernelTC')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save(path, data):
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(data, indent=2) + '\n')
    tmp.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument('--lean', type=Path, required=True)
    parser.add_argument('--packages', type=Path, required=True)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--timeout', type=int, default=240)
    args = parser.parse_args()
    root, lean, packages, build = [p.resolve() for p in
                                  (args.root, args.lean, args.packages, args.build)]
    out = root / 'audit/contraction-frontier'
    run_id = time.strftime('%Y%m%dT%H%M%SZ', time.gmtime()) + '-' + str(time.time_ns() % 1000000000)
    attempt = out / 'attempts' / run_id
    attempt.mkdir(parents=True, exist_ok=False)
    receipt = {'schema': 'contraction-frontier-full-build-v1', 'public_byline': 'Dom the Developer',
               'success': False, 'status': 'started', 'baseline_commit': BASE_COMMIT,
               'attempt_directory': str(attempt), 'verifier_sha256': sha(__file__),
               'project_cache_reuse': False, 'axiom_audit': 'not_run'}

    def checkpoint():
        save(attempt / 'verification.json', receipt)
        save(out / 'verification.json', receipt)

    checkpoint()
    try:
        require(not build.exists(), 'Build directory already exists; use a fresh path')
        require(not build.is_relative_to(root), 'Build objects must be outside source tree')
        require(0 < args.timeout <= 600, 'Timeout must be positive and at most 600 seconds')
        require(sha(lean) == COMPILER_SHA, 'Compiler binary differs from the pinned Linux Lean 4.35.0')
        require({p: sha(root / p) for p in PIN_HASHES} == PIN_HASHES, 'Dependency configuration changed')
        helper_path = root / 'check_master.py'
        require(sha(helper_path) == HELPER_SHA, 'Source inventory/compile helper changed')
        spec = importlib.util.spec_from_file_location('master_inventory', helper_path)
        helper = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(helper)
        baseline_path = out / 'baseline-sources.json'
        baseline = json.loads(baseline_path.read_text())
        require(baseline['commit'] == BASE_COMMIT and len(baseline['source_sha256']) == 136,
                'Baseline inventory does not describe the pinned 136-module closure')
        source = lambda name: root / (name.replace('.', '/') + '.lean')
        for name, expected in baseline['source_sha256'].items():
            require(name == 'Master' or sha(source(name)) == expected, 'Baseline source changed: ' + name)
        ordered, visiting, seen = [], set(), set()

        def visit(name):
            if name in seen:
                return
            require(name not in visiting, 'Import cycle: ' + name)
            path = source(name)
            if not path.is_file():
                require(name.split('.')[0] in EXTERNAL, 'Missing local import: ' + name)
                return
            visiting.add(name)
            clean = helper.without_comments(path.read_text())
            require(not re.search(FORBIDDEN, clean), 'Forbidden proof construct: ' + name)
            for dep in helper.imports(path.read_text()):
                visit(dep)
            visiting.remove(name)
            seen.add(name)
            ordered.append(name)

        visit('Master')
        require(set(ordered) == set(baseline['source_sha256']) | NEW, 'Unexpected Master import closure')
        initial = {name: sha(source(name)) for name in ordered}
        theorems = [n for name in ordered for n in helper.public_theorems(source(name).read_text())]
        require(len(theorems) == len(set(theorems)), 'Duplicate theorem inventory names')
        new_theorems = [n for name in sorted(NEW) for n in helper.public_theorems(source(name).read_text())]
        require(len(theorems) - len(new_theorems) == 2176, 'Baseline theorem inventory differs')
        pins, paths = [], []
        for package in json.loads((root / 'lake-manifest.json').read_text())['packages']:
            path = packages / package['name']
            head = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
            require(head == package['rev'], 'External package revision differs: ' + package['name'])
            cache = path / '.lake/build/lib/lean'
            pins.append({'name': package['name'], 'commit': head, 'cache': str(cache), 'cache_present': cache.is_dir()})
            if cache.is_dir():
                paths.append(str(cache))
        receipt.update(module_count=len(ordered), import_closure=ordered, source_sha256=initial,
                       public_theorems=sorted(theorems), new_public_theorems=sorted(new_theorems),
                       new_theorem_count=len(new_theorems), compiler_sha256=sha(lean),
                       compiler_path=str(lean), source_inventory_helper_sha256=sha(helper_path),
                       baseline_inventory_sha256=sha(baseline_path), dependency_pin_sha256=PIN_HASHES,
                       external_packages=pins, build_directory=str(build),
                       external_cache_scope='Pinned package caches reused; external packages not independently rebuilt.',
                       source_scan='passed')
        checkpoint()
        command = [sys.executable, str(helper_path), '--root', str(root), '--lean', str(lean),
                   '--output', str(build), '--timeout', str(args.timeout)]
        for path in paths:
            command += ['--dependency-path', path]
        env = dict(os.environ, LEAN_NUM_THREADS='1')
        env.pop('LEAN_PATH', None)
        started = time.monotonic()
        with (attempt / 'build.log').open('w') as log:
            result = subprocess.run(command, env=env, stdout=log, stderr=subprocess.STDOUT)
        receipt.update(command=command, exit_code=result.returncode, seconds=round(time.monotonic() - started, 3))
        require(result.returncode == 0, 'Fresh build/audit failed; inspect build.log and the build directory')
        built = json.loads((build / 'verification.json').read_text())
        require(built['success'] and built['axiom_audit'] == 'passed' and built['exact_audit_name_coverage'],
                'Helper did not report a complete axiom audit')
        require(built['public_theorems'] == sorted(theorems) and
                {row['module'] for row in built['modules']} == set(ordered), 'Build inventory differs')
        require(all(row['verification'] == 'fresh_compilation' and row['exit_code'] == 0
                    for row in built['modules']), 'Project object reuse or failed compilation detected')
        require(set(built['observed_axioms']) <= ALLOWED_AXIOMS, 'Unexpected theorem axiom')
        for row in built['modules']:
            name = row['module']
            obj = build / (name.replace('.', '/') + '.olean')
            require(row['sha256'] == initial[name] and sha(source(name)) == initial[name], 'Source changed: ' + name)
            require(sha(obj) == row['object_sha256'], 'Object changed: ' + name)
            row['sidecar_sha256'] = {suffix: sha(str(obj) + suffix) for suffix in ('.private', '.server')
                                     if Path(str(obj) + suffix).is_file()}
        for path in build.glob('*.log'):
            shutil.copy2(path, attempt / path.name)
        shutil.copy2(build / 'MasterAxiomAudit.lean', attempt / 'MasterAxiomAudit.lean')
        receipt.update(compiler=built['compiler'], toolchain_pin=built['toolchain_pin'],
                       dependency_paths=built['dependency_paths'], modules=built['modules'],
                       returned_theorem_count=built['returned_theorem_count'],
                       exact_audit_name_coverage=True, observed_axioms=built['observed_axioms'],
                       axiom_audit='passed', source_and_object_hashes_revalidated=True,
                       artifact_sha256={p.name: sha(p) for p in attempt.iterdir()
                                        if p.is_file() and p.name != 'verification.json'},
                       success=True, status='verified_full_project_rebuild')
        checkpoint()
        print(json.dumps({key: receipt[key] for key in ('status', 'success', 'module_count',
                          'new_theorem_count', 'returned_theorem_count', 'seconds')}), flush=True)
        return 0
    except Exception as error:
        receipt.update(success=False, status='failed', error=str(error))
        checkpoint()
        print(str(error), file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
