#!/usr/bin/env python3
"""Run the uploaded programs unchanged and retain machine-readable provenance.

No script import or input rewrite is used for the six original replays. os.wait4
measures the Python child, including interpreter and dependency startup. Separate
AST-only generator replays record the exact seeded corpora and actual bit sizes.
The extra verify_seed_0 run is explicitly distinct from the unseeded original.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import platform
import signal
import subprocess
import sys
import time
from datetime import datetime, timezone
from importlib.metadata import version


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path: Path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def capture_corpora(source: Path, output: Path):
    schedule = {
        "extract.py": [("balanced", b, 1) for b in [24, 28, 32, 36, 40, 44, 48]]
        + [("close", b, 1) for b in [24, 32, 40, 48]],
        "wall.py": [("balanced", b, 1) for b in [32, 48, 64, 96, 128, 160, 192, 256]],
        "cov.py": [("balanced", 36, 120), ("balanced", 44, 60), ("balanced", 50, 30)],
        "mitm2.py": [("balanced", b, 1) for b in [28, 36, 44]],
    }
    corpora, summaries = {}, {}
    for filename, settings in schedule.items():
        tree = ast.parse((source / filename).read_text())
        nodes = []
        for node in tree.body:
            if isinstance(node, (ast.Import, ast.ImportFrom, ast.FunctionDef)):
                nodes.append(node)
            elif (isinstance(node, ast.Expr) and isinstance(node.value, ast.Call)
                  and isinstance(node.value.func, ast.Attribute)
                  and isinstance(node.value.func.value, ast.Name)
                  and node.value.func.value.id == "random"
                  and node.value.func.attr == "seed"):
                nodes.append(node)
        module = ast.Module(body=nodes, type_ignores=[])
        namespace = {}
        exec(compile(module, str(source / filename), "exec"), namespace)
        records, groups = [], []
        for geometry, requested_bits, count in settings:
            actual = []
            for trial in range(count):
                N, p, q = map(int, namespace[geometry](requested_bits))
                actual.append(N.bit_length())
                records.append({
                    "geometry": geometry, "requested_bits": requested_bits,
                    "trial_in_group": trial, "actual_bits": N.bit_length(),
                    "N": str(N), "p": str(p), "q": str(q),
                })
            groups.append({"geometry": geometry, "requested_bits": requested_bits,
                           "count": count, "actual_bits_histogram": dict(Counter(actual))})
        corpora[filename], summaries[filename] = records, groups
    write_json(output / "seeded_corpora.json", corpora)
    write_json(output / "actual_bit_sizes.json", summaries)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path,
                        default=Path(__file__).resolve().parent / "original")
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[2] / "artifacts/missing-sum-extraction/original-replay")
    parser.add_argument("--timeout", type=float, default=900)
    args = parser.parse_args()
    source, output = args.source.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    cpuinfo = Path("/proc/cpuinfo").read_text()
    cpu_model = next((line.split(":", 1)[1].strip() for line in cpuinfo.splitlines()
                      if line.startswith("model name")), None)
    metadata = {
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "python": sys.version, "python_executable": sys.executable,
        "platform": platform.platform(), "cpu_model": cpu_model,
        "logical_cpu_count": os.cpu_count(),
        "affinity_cpu_count": len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
        "dependencies": {name: version(name) for name in ["numpy", "sympy"]},
        "source_sha256": {p.name: sha256(p) for p in sorted(source.iterdir()) if p.is_file()},
        "measurement_note": "Sequential child runs in a shared container; os.wait4 per-process usage includes interpreter/dependency startup; max RSS is KiB on Linux. No CPU pinning or isolation. Driver wall time polls at 0.05-second intervals.",
        "runs": [],
    }
    archive = source.parent / "upload" / "missing_sum_experiments.zip"
    if archive.exists():
        metadata["uploaded_zip_sha256"] = sha256(archive)
    runs = [(name.removesuffix(".py"), [sys.executable, str(source / name)])
            for name in ["verify.py", "extract.py", "wall.py", "cov.py", "mitm2.py", "ceil2.py"]]
    runs.append(("verify_seed_0", [sys.executable, "-c",
                  "import random,runpy,sys; random.seed(0); runpy.run_path(sys.argv[1],run_name='__main__')",
                  str(source / "verify.py")]))
    for name, argv in runs:
        metrics = output / (name + ".time.json")
        started = time.perf_counter()
        timed_out = False
        stdout_path, stderr_path = output / (name + ".stdout.txt"), output / (name + ".stderr.txt")
        with stdout_path.open("wb") as stdout_file, stderr_path.open("wb") as stderr_file:
            child = subprocess.Popen(argv, cwd=source, stdout=stdout_file,
                                     stderr=stderr_file, start_new_session=True)
            while True:
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    break
                if time.perf_counter() - started > args.timeout:
                    timed_out = True
                    os.killpg(child.pid, signal.SIGKILL)
                    pid, status, usage = os.wait4(child.pid, 0)
                    break
                time.sleep(0.05)
            child.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter() - started
        stdout, stderr = stdout_path.read_bytes(), stderr_path.read_bytes()
        measured = {"elapsed_seconds": elapsed, "user_cpu_seconds": usage.ru_utime,
                    "system_cpu_seconds": usage.ru_stime, "max_rss_kib": usage.ru_maxrss,
                    "exit_status": child.returncode}
        write_json(metrics, measured)
        record = {"name": name, "command": argv, "returncode": child.returncode,
                  "timed_out": timed_out, "driver_wall_seconds": elapsed,
                  "resource_metrics": measured, "stdout_sha256": hashlib.sha256(stdout).hexdigest(),
                  "stderr_sha256": hashlib.sha256(stderr).hexdigest()}
        metadata["runs"].append(record)
        write_json(output / "run_manifest.json", metadata)
        print(json.dumps(record), flush=True)
    capture_corpora(source, output)
    metadata["finished_utc"] = datetime.now(timezone.utc).isoformat()
    metadata["source_unchanged"] = all(sha256(source / name) == expected
                                       for name, expected in metadata["source_sha256"].items())
    write_json(output / "run_manifest.json", metadata)


if __name__ == "__main__":
    main()
