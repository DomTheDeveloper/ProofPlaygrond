#!/usr/bin/env python3
"""Run the complete bounded atlas checks and record measured costs."""
from pathlib import Path
import argparse
import hashlib
import json
import platform
import subprocess
import sys
import time
HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / 'artifacts' / 'reverse-route-atlas'
SCRIPTS = ['build_catalog.py', 'sweep_order_audit.py', 'exhaustive_schedules.py',
           'check_low_bit_equations.py', 'fit_boolean_patterns.py',
           'check_polynomial_patterns.py']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--skip-path-rebuild', action='store_true')
    args = parser.parse_args()
    DATA.mkdir(parents=True, exist_ok=True)
    runs = []
    for name in SCRIPTS:
        if args.skip_path_rebuild and name == 'build_catalog.py':
            continue
        started = time.perf_counter()
        result = subprocess.run([sys.executable, str(HERE/name)], text=True,
                                capture_output=True, timeout=180)
        elapsed = time.perf_counter()-started
        (DATA/(name.removesuffix('.py')+'.log')).write_text(result.stdout+result.stderr)
        runs.append(dict(script=name, exit_code=result.returncode,
                         elapsed_seconds=elapsed,
                         source_sha256=hashlib.sha256((HERE/name).read_bytes()).hexdigest()))
        print(json.dumps(runs[-1]), flush=True)
        if result.returncode:
            raise SystemExit(result.stdout+result.stderr)
    summary = json.loads((DATA/'summary.json').read_text())
    assert summary['width_specific_pairs'] == 2126
    assert summary['explicit_path_count'] == 1632333
    receipt = dict(python=platform.python_version(), platform=platform.system(),
                   runs=runs, all_completed=True,
                   scope='Known small prime pairs; operand widths at most eight.',
                   costs={'construction_seconds':sum(r['elapsed_seconds'] for r in runs),
                          'online_factor_recovery':'not implemented for arbitrary width',
                          'peak_memory':'not measured',
                          'dataset_bytes':sum(p.stat().st_size for p in DATA.rglob('*') if p.is_file())})
    (DATA/'reproduction.json').write_text(json.dumps(receipt, indent=2)+'\n')


if __name__ == '__main__':
    main()
