#!/usr/bin/env python3
"""Compile and check exactly the toy widths 2..10. By Dom the Developer."""
import csv
import datetime
import hashlib
import json
import platform
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".build"
BUILD.mkdir(exist_ok=True)
command = ["g++", "-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror",
           "verify_graph.cpp", "-o", ".build/verify_graph"]
subprocess.run(command, cwd=ROOT, check=True)
rows = []
for width in range(2, 11):
    raw = subprocess.run([str(BUILD / "verify_graph"), str(width)],
                         cwd=ROOT, capture_output=True, text=True, check=True)
    rows.append(json.loads(raw.stdout))

source_hash = hashlib.sha256((ROOT / "verify_graph.cpp").read_bytes()).hexdigest()
result = {
    "public_byline": "Dom the Developer",
    "status": "bounded checks of explicit answer tables, not blind factor recovery",
    "domain": "distinct primes p > q; both primes are below 2^n",
    "width_min": 2,
    "width_max": 10,
    "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "environment": {
        "platform": platform.platform(),
        "machine": platform.machine(),
        "python": platform.python_version(),
        "compiler": subprocess.run(["g++", "--version"], capture_output=True,
                                   text=True, check=True).stdout.splitlines()[0],
        "compile_command": command,
    },
    "source_sha256": source_hash,
    "total_width_specific_prime_pairs_checked": sum(r["strict_prime_pairs_checked"] for r in rows),
    "total_width_specific_words_checked": sum(r["words_checked"] for r in rows),
    "models": [
        "The graph is built from a forward enumeration of all known prime pairs.",
        "The abstract data register is separate from all allocated construction tables.",
        "All words are checked in both permutation/inverse directions.",
        "Parity is corrected on unused inputs 0 and 1, then independently checked by cycles.",
        "Online timings are repeated hot-table lookups on keys used in construction.",
        "No unknown large semiprime and no cryptographic target was tested.",
        "Peak RSS is measured in a fresh Linux child process for each width.",
        "getrusage can retain a pre-exec launcher high-water mark; /proc VmHWM describes the current executable address space.",
        "Vector capacity bytes exclude allocator metadata, stack, code and shared libraries.",
        "Tiny-width timings are environmental measurements, not asymptotic estimates.",
    ],
    "widths": rows,
}
(ROOT / "results.json").write_text(json.dumps(result, indent=2) + "\n")
with (ROOT / "results.csv").open("w", newline="") as handle:
    writer = csv.DictWriter(handle, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
print(json.dumps({k: result[k] for k in ["status", "source_sha256",
      "total_width_specific_prime_pairs_checked", "total_width_specific_words_checked"]}, indent=2))
print("All widths 2..10 passed; results.json and results.csv written.")
