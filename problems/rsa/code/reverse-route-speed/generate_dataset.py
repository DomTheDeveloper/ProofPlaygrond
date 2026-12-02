#!/usr/bin/env python3
"""Reproduce the fixed synthetic dataset. By Dom the Developer.

No target arguments are accepted. Existing files must match byte for byte;
this wrapper never silently changes the frozen benchmark inputs.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys

HERE = Path(__file__).resolve().parent
ARTIFACTS = HERE.parents[1] / 'artifacts/reverse-route-speed/benchmark'
spec = importlib.util.spec_from_file_location(
    'reverse_speed_frozen_generator', HERE / 'dataset_generator_frozen.py')
frozen = importlib.util.module_from_spec(spec)
spec.loader.exec_module(frozen)


def serialized(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def write_or_confirm(path, payload):
    if path.exists():
        if path.read_bytes() != payload:
            raise RuntimeError(f'Frozen artifact differs: {path.name}')
    else:
        path.write_bytes(payload)


def main():
    if len(sys.argv) != 1:
        raise SystemExit('This fixed-dataset generator accepts no arguments.')
    data, answers = frozen.construct()
    payload = serialized(data)
    digest = hashlib.sha256(payload).hexdigest()
    expected = {
        'schema': 'reverse-recovery-expected-v1',
        'public_byline': 'Dom the Developer',
        'dataset_sha256': digest,
        'use': 'Verification and generation provenance only. Never supplied to a solver.',
        'answers': answers,
    }
    ARTIFACTS.mkdir(parents=True, exist_ok=True)
    write_or_confirm(ARTIFACTS / 'dataset.json', payload)
    write_or_confirm(ARTIFACTS / 'expected.json', serialized(expected))
    print(json.dumps({'cases': len(answers), 'dataset_sha256': digest,
                      'frozen_artifacts_reproduced': True,
                      'recovery_calls': 0}, indent=2))


if __name__ == '__main__':
    main()
