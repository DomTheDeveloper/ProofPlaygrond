#!/usr/bin/env python3
"""Compile and audit the bounded small-width circuit correctness proof.

Byline: Dom the Developer
Usage: python verify.py --lean /path/to/lean
Requires Lean 4.35.0; no mathlib or network dependency.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    source = (root / "SmallWidthCircuits.lean").read_text()
    namespace = None
    names = []
    for line in source.splitlines():
        if line.startswith("namespace "):
            namespace = line.split()[1]
        match = re.match(r"theorem ([A-Za-z_][\w.]*)", line)
        if match:
            names.append(namespace + "." + match.group(1))
    audit = "import SmallWidthCircuits\n\n" + "\n".join(
        "#print axioms " + name for name in names
    ) + "\n"
    (root / "SmallWidthAudit.lean").write_text(audit)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(root)
    commands = [
        [args.lean, "--version"],
        [args.lean, "-o", "SmallWidthCircuits.olean", "SmallWidthCircuits.lean"],
        [args.lean, "SmallWidthAudit.lean"],
    ]
    log, records = [], []
    for command in commands:
        start = time.perf_counter()
        result = subprocess.run(command, cwd=root, env=env, capture_output=True, text=True)
        display = ["lean", *command[1:]]
        output = result.stdout + result.stderr
        records.append({"command": display, "exit_code": result.returncode,
                        "elapsed_seconds": time.perf_counter() - start})
        log.append("COMMAND: " + " ".join(display) + "\n" + output)
        (root / "SmallWidthCircuits.verification.log").write_text("\n".join(log))
        if result.returncode or "sorryAx" in output:
            raise SystemExit("Kernel verification failed; inspect SmallWidthCircuits.verification.log")
    pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    found = re.findall(pattern, log[-1], flags=re.DOTALL)
    if {name for name, _ in found} != set(names):
        raise SystemExit("Theorem audit coverage mismatch")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    dependencies = {}
    for name, axioms in found:
        dependencies[name] = [x.strip() for x in axioms.split(",") if x.strip()]
        if not set(dependencies[name]).issubset(allowed):
            raise SystemExit("Unexpected axiom dependency: " + name)
    if "Lean (version 4.35.0," not in log[0]:
        raise SystemExit("Unexpected compiler version")
    report = {
        "status": "passed",
        "toolchain": "leanprover/lean4:v4.35.0",
        "compiler": log[0].splitlines()[1],
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "theorems_audited": len(names),
        "new_axioms_or_admitted_proofs": False,
        "dependencies": dependencies,
        "coverage": [
            "Width-two one-gate values and zero-gate failure",
            "Eight-gate width-three validity and all six promised mappings",
            "Both inverse compositions on all 64 words",
            "Finite column-mask arithmetic used in the all-width obstruction",
        ],
        "not_formalized_or_claimed": [
            "The exhaustive lower bound excluding seven-gate circuits",
            "The complete Bertrand-based all-width 2n lower bound",
            "A polynomial-size all-width circuit family or generator",
        ],
        "commands": records,
    }
    (root / "SmallWidthCircuits.verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "dependencies"}, indent=2))


if __name__ == "__main__":
    main()
