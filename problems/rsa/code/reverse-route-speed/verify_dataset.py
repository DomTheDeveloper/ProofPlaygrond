#!/usr/bin/env python3
"""Verify the published fixed dataset. By Dom the Developer.

The immutable independent sieve validator is imported from its archived
source. Paths are repository relative and no recovery solver is imported.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import platform
import sys

HERE = Path(__file__).resolve().parent
ARTIFACTS = HERE.parents[1] / 'artifacts/reverse-route-speed/benchmark'
FIXED_DATASET_SHA256 = 'fcc4c535a21a6e956f8ecbc18077600ccac5e45e7976f69162b3e8291964e312'
spec = importlib.util.spec_from_file_location(
    'reverse_speed_frozen_validator', HERE / 'dataset_verifier_frozen.py')
frozen = importlib.util.module_from_spec(spec)
spec.loader.exec_module(frozen)
verify_dataset = frozen.verify_dataset


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    if len(sys.argv) != 1:
        raise SystemExit('This fixed-dataset verifier accepts no arguments.')
    dataset_path = ARTIFACTS / 'dataset.json'
    expected_path = ARTIFACTS / 'expected.json'
    frozen.require(sha(dataset_path) == FIXED_DATASET_SHA256,
                   'Frozen dataset bytes have changed')
    data = json.loads(dataset_path.read_text())
    frozen.require(sha(HERE / 'dataset_generator_frozen.py') == data['generator_sha256'],
                   'Frozen generator bytes have changed')
    report = verify_dataset(dataset_path, expected_path)
    report.update({
        'generator_sha256': data['generator_sha256'],
        'verifier_sha256': sha(HERE / 'dataset_verifier_frozen.py'),
        'publication_wrapper_sha256': sha(Path(__file__)),
        'protocol_sha256': sha(HERE / 'BENCHMARK_PROTOCOL.md'),
        'python': platform.python_version(), 'machine': platform.machine(),
        'paths': {
            'dataset': 'problems/rsa/artifacts/reverse-route-speed/benchmark/dataset.json',
            'expected': 'problems/rsa/artifacts/reverse-route-speed/benchmark/expected.json',
            'frozen_generator': 'problems/rsa/code/reverse-route-speed/dataset_generator_frozen.py',
            'frozen_validator': 'problems/rsa/code/reverse-route-speed/dataset_verifier_frozen.py',
            'wrapper': 'problems/rsa/code/reverse-route-speed/verify_dataset.py',
        },
    })
    (ARTIFACTS / 'dataset-verification.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n')
    keys = ('all_verified', 'cases', 'complete_small_cases', 'training_cases',
            'held_out_test_cases', 'largest_actual_N',
            'largest_actual_bit_length', 'solver_runs')
    print(json.dumps({k: report[k] for k in keys}, indent=2))


if __name__ == '__main__':
    main()
