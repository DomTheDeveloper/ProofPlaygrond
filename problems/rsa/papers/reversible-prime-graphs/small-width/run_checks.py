#!/usr/bin/env python3
"""Reproduce finite NCT bounds and replay witnesses. By Dom the Developer."""
import hashlib
import json
import platform
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / '.build'
BUILD.mkdir(exist_ok=True)
compiler = subprocess.check_output(['g++', '--version'], text=True).splitlines()[0]
started = time.perf_counter()
subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                str(ROOT / 'exhaustive_nct.cpp'), '-o', str(BUILD / 'exhaustive_nct')], check=True)
compile_seconds = time.perf_counter() - started
runs = []
for width, budget, expected in [(2, 0, 'UNSAT'), (2, 1, 'SAT'),
                                 (3, 7, 'UNSAT'), (3, 8, 'SAT'), (4, 10, 'UNSAT')]:
    started = time.perf_counter()
    output = subprocess.check_output([str(BUILD / 'exhaustive_nct'), str(width), str(budget)],
                                     text=True, timeout=60)
    record = json.loads(output)
    record['full_process_elapsed_seconds'] = time.perf_counter() - started
    assert record['status'] == expected, (width, budget, record)
    runs.append(record)
    print(json.dumps({k: record[k] for k in ['operand_bits', 'max_gates', 'status',
                                           'expanded_calls', 'full_process_elapsed_seconds']}), flush=True)
subprocess.run(['python3', str(ROOT / 'verify_circuits.py')], cwd=ROOT, check=True)
files = ['exhaustive_nct.cpp', 'verify_circuits.py', 'circuits.json']
report = {
    'byline': 'Dom the Developer', 'status': 'passed', 'compiler': compiler,
    'python': platform.python_version(), 'compile_seconds': compile_seconds,
    'model': 'Positive NOT/CNOT/Toffoli; unit sequential gate cost; 2n wires; no ancilla; fixed external schedule',
    'promise': 'All primes 2 <= q < p < 2**n; E=(p<<n)|q maps to p*q; other inputs unspecified',
    'timing_note': 'elapsed_ns times exhaustive search only; full_process_elapsed_seconds includes startup and specification construction; compilation is separate. These are not factor-recovery benchmarks.',
    'source_sha256': {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in files},
    'runs': runs,
    'conclusions': {'n2_optimum': 1, 'n3_optimum': 8, 'n4_lower_bound': 11},
    'proof_scope': 'Computational exhaustion with a written completeness argument. Lean verifies the bounded circuit, not the exhaustive lower-bound search.'
}
(ROOT / 'exhaustive-results.json').write_text(json.dumps(report, indent=2) + '\n')
