#!/usr/bin/env python3
"""Compile a requested master import closure and audit its public theorems.

By Dom the Developer. Uses the caller's pinned Lean and dependency cache. It
does not rebuild the whole repository or treat archived sources as verified.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


RESUME_CACHE_SCHEMA = 'local-import-closure-sha256-v1'


def compilation_fingerprint(module: str, source_hash: str, object_hash: str,
                            dependencies: dict[str, str], environment_hash: str) -> str:
    """Bind a checked object to its full local import closure, recursively.

    Import-only modules can emit identical objects after a dependency changes.
    Including each dependency's fingerprint, rather than only its object hash,
    propagates that change to every importer. External packages remain the
    caller's pinned, immutable dependency cache, as for a fresh invocation.
    """
    payload = {'schema': RESUME_CACHE_SCHEMA, 'module': module,
               'source_sha256': source_hash, 'object_sha256': object_hash,
               'local_dependency_fingerprints': dependencies,
               'resume_environment_sha256': environment_hash}
    return hashlib.sha256(json.dumps(payload, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def without_comments(text: str) -> str:
    """Remove nested Lean comments and string contents while retaining lines."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        pair = text[i:i + 2]
        c = text[i]
        if depth:
            if pair == '/-':
                depth += 1; out.extend('  '); i += 2
            elif pair == '-/':
                depth -= 1; out.extend('  '); i += 2
            else:
                out.append('\n' if c == '\n' else ' '); i += 1
        elif string:
            if c == '\\' and i + 1 < len(text):
                out.extend('  '); i += 2
            else:
                if c == '"': string = False
                out.append('\n' if c == '\n' else ' '); i += 1
        elif pair == '/-':
            depth = 1; out.extend('  '); i += 2
        elif pair == '--':
            end = text.find('\n', i)
            end = len(text) if end < 0 else end
            out.extend(' ' * (end - i)); i = end
        elif c == '"':
            string = True; out.append(' '); i += 1
        else:
            out.append(c); i += 1
    return ''.join(out)


def imports(source: str) -> list[str]:
    clean = without_comments(source)
    answer = []
    for line in clean.splitlines():
        match = re.match(r'^\s*(?:(?:public|meta)\s+)*import\s+(.+)$', line)
        if match:
            answer.extend(name for name in match.group(1).split() if name != 'all')
    return answer


def public_theorems(source: str) -> list[str]:
    """Inventory ordinary named namespace/section declarations, not examples."""
    answer, stack = [], []
    clean = without_comments(source)
    clean = re.sub(r'@\[[^\]]*\]', lambda m: '\n' * m.group().count('\n'), clean)
    for line in clean.splitlines():
        line = line.strip()
        m = re.match(r'^(?:(?:public|noncomputable)\s+)?(namespace|section)\b\s*([\w.\u0080-\uffff]*)', line)
        if m:
            stack.append((m.group(1), m.group(2))); continue
        if line == 'mutual':
            stack.append(('section', '')); continue
        m = re.match(r'^end(?:\s+([\w.\u0080-\uffff]+))?\s*$', line)
        if m:
            if stack: stack.pop()
            continue
        m = re.match(r'^(?P<mods>(?:(?:private|protected|public|noncomputable)\s+)*)'
                     r'(?:theorem|lemma)\s+([\w.\u0080-\uffff\']+)', line)
        if m and 'private' not in m.group('mods'):
            name = m.group(2)
            prefix = '.'.join(n for kind, n in stack if kind == 'namespace' and n)
            answer.append(prefix + '.' + name if prefix else name)
    return answer


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--target', default='Master')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--dependency-path', action='append', default=[])
    parser.add_argument('--timeout', type=int, default=240)
    parser.add_argument('--skip-axiom-audit', action='store_true')
    parser.add_argument('--resume', action='store_true',
                        help='Reuse successful compilations only when compiler, source, object and full local import-closure fingerprints match')
    parser.add_argument('--external-root', action='append', default=[])
    args = parser.parse_args()
    root, out = args.root.resolve(), args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    paths = [str(out), *args.dependency_path]
    if env.get('LEAN_PATH'): paths.append(env['LEAN_PATH'])
    env['LEAN_PATH'] = ':'.join(paths)
    modules, seen, externals = [], set(), set()
    allowed_external = {'Init', 'Std', 'Lean', 'Lake', 'Mathlib', 'Aesop',
                        'Batteries', 'Qq', 'ProofWidgets', 'Plausible',
                        'LeanSearchClient', 'ImportGraph', 'Cli', *args.external_root}

    def visit(module: str) -> None:
        if module in seen: return
        seen.add(module)
        source = root / (module.replace('.', '/') + '.lean')
        if not source.exists():
            if module.split('.')[0] not in allowed_external:
                raise SystemExit(f'Missing local import: {module}; no implicit cache fallback allowed')
            externals.add(module)
            return
        for dep in imports(source.read_text()): visit(dep)
        modules.append((module, source))

    visit(args.target)
    if not modules: raise SystemExit('Requested local target not found')
    version = subprocess.check_output([args.lean, '--version'], text=True).strip()
    pin = (root / 'lean-toolchain').read_text().strip() if (root / 'lean-toolchain').exists() else None
    if pin and pin.split(':v')[-1] not in version:
        raise SystemExit(f'Compiler does not match {pin}: {version}')
    resume_environment = {'compiler': version, 'dependency_paths': paths,
                          'pin_file_sha256': {
                              name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                              if (root / name).exists() else None
                              for name in ('lean-toolchain', 'lake-manifest.json')}}
    environment_hash = hashlib.sha256(json.dumps(resume_environment, sort_keys=True,
                                      separators=(',', ':')).encode()).hexdigest()
    prior = {}
    receipt_file = out / 'verification.json'
    if args.resume and receipt_file.exists():
        previous = json.loads(receipt_file.read_text())
        if (previous.get('resume_cache_schema') == RESUME_CACHE_SCHEMA and
                previous.get('resume_environment_sha256') == environment_hash and
                previous.get('compiler') == version and
                previous.get('dependency_paths') == paths):
            prior = {m['module']: m for m in previous.get('modules', [])
                     if m.get('exit_code') == 0}
    receipt = {'compiler': version, 'target': args.target, 'modules': [],
               'resume_cache_schema': RESUME_CACHE_SCHEMA,
               'resume_environment': resume_environment,
               'resume_environment_sha256': environment_hash,
               'toolchain_pin': pin, 'external_imports': sorted(externals),
               'dependency_paths': paths, 'public_theorems': [], 'axiom_audit': 'not_run',
               'compiled_successfully': False, 'success': False}
    object_hashes = {}
    closure_fingerprints = {}
    forbidden = r'\b(sorry|admit|native_decide|axiom|unsafe)\b|Lean\.(trustCompiler|ofReduceBool|ofReduce)\b'
    for module, source in modules:
        original = source.read_bytes()
        source_hash = hashlib.sha256(original).hexdigest()
        clean = without_comments(original.decode())
        if re.search(forbidden, clean):
            raise SystemExit(f'Forbidden construct in checked closure: {source}')
        dest = out / (module.replace('.', '/') + '.olean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        dependencies = {name: object_hashes[name] for name in imports(original.decode())
                        if name in object_hashes}
        dependency_fingerprints = {name: closure_fingerprints[name] for name in dependencies}
        cached_object_hash = hashlib.sha256(dest.read_bytes()).hexdigest() if dest.exists() else None
        cached_fingerprint = (compilation_fingerprint(module, source_hash, cached_object_hash,
                              dependency_fingerprints, environment_hash)
                              if cached_object_hash is not None else None)
        old = prior.get(module, {})
        reuse = (cached_object_hash is not None and old.get('sha256') == source_hash and
                 old.get('object_sha256') == cached_object_hash and
                 old.get('local_dependency_objects') == dependencies and
                 old.get('local_dependency_fingerprints') == dependency_fingerprints and
                 old.get('closure_sha256') == cached_fingerprint)
        start = time.monotonic()
        if reuse:
            exit_code = 0
        else:
            result = subprocess.run([args.lean, '-j1', '-DwarningAsError=true', '-o', str(dest),
                                     str(source.relative_to(root))], cwd=root, env=env,
                                    capture_output=True, text=True, timeout=args.timeout)
            log = result.stdout + result.stderr
            exit_code = result.returncode
            (out / (module.replace('.', '_') + '.log')).write_text(log)
        if hashlib.sha256(source.read_bytes()).hexdigest() != source_hash:
            raise SystemExit(f'Source changed during compilation: {source}')
        object_hash = hashlib.sha256(dest.read_bytes()).hexdigest() if exit_code == 0 else None
        if reuse and object_hash != cached_object_hash:
            raise SystemExit(f'Object changed during cache validation: {dest}')
        closure_fingerprint = None
        if object_hash is not None:
            object_hashes[module] = object_hash
            closure_fingerprint = compilation_fingerprint(module, source_hash, object_hash,
                                                           dependency_fingerprints, environment_hash)
            closure_fingerprints[module] = closure_fingerprint
        receipt['modules'].append({'module': module, 'sha256': source_hash,
                                   'object_sha256': object_hash,
                                   'local_dependency_objects': dependencies,
                                   'local_dependency_fingerprints': dependency_fingerprints,
                                   'closure_sha256': closure_fingerprint,
                                   'verification': 'reused_matching_compilation' if reuse else 'fresh_compilation',
                                   'exit_code': exit_code,
                                   'seconds': round(time.monotonic() - start, 3)})
        print(module, exit_code, 'reused' if reuse else 'fresh', flush=True)
        (out / 'verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
        if exit_code: raise SystemExit(log)
        receipt['public_theorems'].extend(public_theorems(source.read_text()))
    receipt['public_theorems'] = sorted(set(receipt['public_theorems']))
    receipt['compiled_successfully'] = True
    if not args.skip_axiom_audit:
        audit = out / 'MasterAxiomAudit.lean'
        audit.write_text('import ' + args.target + '\n\n' + '\n'.join(
            '#print axioms ' + name for name in receipt['public_theorems']) + '\n')
        result = subprocess.run([args.lean, '-j1', '-DwarningAsError=true', str(audit)],
                                cwd=root, env=env, capture_output=True, text=True, timeout=args.timeout)
        log = result.stdout + result.stderr
        (out / 'axioms.log').write_text(log)
        permitted = {'propext', 'Classical.choice', 'Quot.sound'}
        observed = set()
        for block in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S):
            observed.update(x.strip() for x in block.split(',') if x.strip())
        returned_names = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
        names_ok = (set(returned_names) == set(receipt['public_theorems']) and
                    len(returned_names) == len(receipt['public_theorems']))
        receipt['observed_axioms'] = sorted(observed)
        receipt['returned_theorem_count'] = len(returned_names)
        receipt['exact_audit_name_coverage'] = names_ok
        receipt['axiom_audit'] = 'passed' if result.returncode == 0 and observed <= permitted and names_ok else 'failed'
        if result.returncode or not observed <= permitted or not names_ok:
            (out / 'verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
            raise SystemExit(log)
    receipt['success'] = receipt['axiom_audit'] == 'passed'
    receipt['status'] = 'verified' if receipt['success'] else 'compiled_without_axiom_audit'
    (out / 'verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'checked_modules': len(modules),
                      'inventoried_theorems': len(receipt['public_theorems']),
                      'audited_theorems': len(receipt['public_theorems']) if receipt['success'] else 0,
                      'status': receipt['status'], 'success': receipt['success']}), flush=True)


if __name__ == '__main__':
    main()
