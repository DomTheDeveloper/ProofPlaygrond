#!/usr/bin/env python3
"""Replay the generalized-sieve targets and audit every public named declaration.

Run from any directory with the repository's Lean 4.35.0 toolchain on PATH.
This script does not run arithmetic searches or a repository-wide build.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULES = (
    "GeneralizedSieve", "EquationFamilies", "SharedSignature",
    "ArithmeticCertificates", "FloorCrossing", "PredicateCost",
    "FiniteCoverage", "SymmetricNormalForm", "VariableFloorCrossing",
    "RedundantFilters", "ObservationFibres", "FiniteCompression",
    "PeriodicAggregate", "WeightedPredicateCost", "WeightedCompression",
    "ReuseAccounting", "QuadraticPeriods", "DiscriminantSupport",
    "SharedCoordinateInjectivity", "GeneralizedFramework",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLARATION = re.compile(
    r"^(?:@\[[^\n]*\]\s*)?(theorem|def|structure|inductive)\s+([A-Za-z_][A-Za-z_0-9]*)",
    re.MULTILINE,
)
PRIVATE_DECLARATION = re.compile(
    r"^private\s+(theorem|def|structure|inductive)\s+([A-Za-z_][A-Za-z_0-9]*)",
    re.MULTILINE,
)
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|native_decide|trustCompiler)\b"
    r"|\bLean\.(?:ofReduce|ofReduceBool)\b"
)


def code_only(source: str) -> str:
    """Mask nested Lean comments and strings for the supplementary token scan."""
    output = list(source)
    i, depth, quoted = 0, 0, False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                output[i:i + 2] = "  "
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                output[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if source[i] != "\n":
                    output[i] = " "
                i += 1
        elif quoted:
            if source[i] == "\\":
                output[i:i + 2] = "  "
                i += 2
            else:
                quoted = source[i] != '"'
                if source[i] != "\n":
                    output[i] = " "
                i += 1
        elif source.startswith("/-", i):
            output[i:i + 2] = "  "
            depth = 1
            i += 2
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                output[i] = " "
                i += 1
        elif source[i] == '"':
            output[i] = " "
            quoted = True
            i += 1
        else:
            i += 1
    if depth or quoted:
        raise RuntimeError("Unclosed comment or string in supplementary scan")
    return "".join(output)


def run(command: list[str], receipt: Path | None = None) -> str:
    result = subprocess.run(command, cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if receipt is not None:
        receipt.write_text("$ " + " ".join(command) + "\n" + result.stdout)
    if result.returncode:
        sys.stdout.write(result.stdout)
        raise RuntimeError(f"Command failed with status {result.returncode}: {command}")
    return result.stdout


def audit_output(output: str, expected_names: set[str]) -> set[str]:
    found = set(re.findall(r"^'([^']+)' (?:depends on axioms|does not depend)",
                           output, re.MULTILINE))
    if found != expected_names:
        raise RuntimeError(f"Audit declaration mismatch: {expected_names ^ found}")
    used: set[str] = set()
    for payload in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output):
        used.update(item.strip() for item in payload.split(",") if item.strip())
    if not used <= ALLOWED_AXIOMS:
        raise RuntimeError(f"Unexpected axiom dependencies: {used - ALLOWED_AXIOMS}")
    if re.search(r"\b(?:warning|error):", output):
        raise RuntimeError("Audit emitted a warning or error")
    return used


def main() -> None:
    receipts = HERE / "receipts"
    receipts.mkdir(exist_ok=True)
    version = run(["lake", "env", "lean", "--version"]).strip()
    if not version.startswith("Lean (version 4.35.0,"):
        raise RuntimeError(f"Expected the repository pin Lean 4.35.0, got {version}")

    records = []
    private_records = []
    hashes = {}
    for module in MODULES:
        path = ROOT / "RSA" / f"{module}.lean"
        source = path.read_text()
        code = code_only(source)
        if hit := FORBIDDEN.search(code):
            raise RuntimeError(f"Forbidden proof token {hit.group()} in {path}")
        relative = path.relative_to(ROOT).as_posix()
        hashes[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
        for match in DECLARATION.finditer(code):
            kind, name = match.groups()
            records.append({"module": f"RSA.{module}", "kind": kind,
                            "name": f"RSA.{module}.{name}", "file": relative,
                            "line": source.count("\n", 0, match.start()) + 1})
        for match in PRIVATE_DECLARATION.finditer(code):
            kind, name = match.groups()
            private_records.append({"module": f"RSA.{module}", "kind": kind,
                                    "source_name": name, "file": relative,
                                    "line": source.count("\n", 0, match.start()) + 1})

    names = {record["name"] for record in records}
    audit_text = "import RSA.GeneralizedFramework\n\n"
    audit_text += "/- Every public named definition, structure, inductive type, and theorem.\n"
    audit_text += "Private proof helpers are covered transitively by these axiom audits. -/\n"
    audit_text += "".join(f"#print axioms {record['name']}\n" for record in records)
    if (HERE / "Audit.lean").read_text() != audit_text:
        raise RuntimeError("Audit.lean does not enumerate the current declaration list")

    run(["lake", "--wfail", "build", "RSA.GeneralizedFramework"],
        receipts / "build.txt")
    output = run(["lake", "env", "lean", "projects/generalized-sieve/Audit.lean"],
                 receipts / "axioms.txt")
    used = audit_output(output, names)

    # These existing modules are replayed as separate, narrowly scoped targets.
    run(["lake", "--wfail", "build", "RSA.CoverageCore", "RSA.WindowGeometry"],
        receipts / "existing-build.txt")
    existing_names = set(re.findall(r"^#print axioms (.+)$",
                                   (HERE / "ExistingAudit.lean").read_text(), re.MULTILINE))
    existing_output = run(
        ["lake", "env", "lean", "projects/generalized-sieve/ExistingAudit.lean"],
        receipts / "existing-axioms.txt")
    existing_used = audit_output(existing_output, existing_names)
    for relative in ("RSA/CoverageCore.lean", "RSA/WindowGeometry.lean"):
        hashes[relative] = hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()

    run([sys.executable, "projects/generalized-sieve/toy_checks.py"],
        receipts / "toy-output.txt")
    toy = json.loads((receipts / "toy-checks.json").read_text())
    if toy["status"] != "passed":
        raise RuntimeError("Bounded checks did not pass")
    run([sys.executable, "projects/generalized-sieve/compression_checks.py"],
        receipts / "compression-output.txt")
    compression = json.loads((receipts / "compression-checks.json").read_text())
    if compression["status"] != "passed":
        raise RuntimeError("Bounded compression checks did not pass")
    run([sys.executable, "projects/generalized-sieve/arithmetic_checks.py"],
        receipts / "arithmetic-output.txt")
    arithmetic = json.loads((receipts / "arithmetic-checks.json").read_text())
    if arithmetic["status"] != "passed":
        raise RuntimeError("Bounded arithmetic checks did not pass")
    for path in (HERE / "Audit.lean", HERE / "ExistingAudit.lean", Path(__file__),
                 HERE / "toy_checks.py", receipts / "toy-checks.json",
                 HERE / "compression_checks.py", receipts / "compression-checks.json",
                 HERE / "arithmetic_checks.py", receipts / "arithmetic-checks.json"):
        hashes[path.relative_to(ROOT).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    summary = {
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "lean_version": version,
        "project_dependencies": ["Lean standard library"],
        "new_module_count": len(MODULES),
        "new_theorem_count": sum(r["kind"] == "theorem" for r in records),
        "new_named_declaration_count": len(records),
        "declaration_count_scope": "Explicit public source declarations; private helpers recorded separately",
        "private_helper_count": len(private_records),
        "private_helpers": private_records,
        "private_helper_audit": "Transitive dependencies of audited public theorems",
        "new_axioms_used": sorted(used),
        "existing_terminal_theorems_audited": sorted(existing_names),
        "existing_axioms_used": sorted(existing_used),
        "source_token_scan": "passed; supplementary to kernel axiom audit",
        "bounded_checks": "passed; see toy-checks.json, compression-checks.json and arithmetic-checks.json; not a factoring benchmark",
        "repository_wide_build": False,
        "source_sha256": hashes,
        "declarations": records,
    }
    (receipts / "verification.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"PASS: {len(MODULES)} modules, {summary['new_theorem_count']} theorems, "
          f"{len(records)} public declarations audited; only standard axioms.")
    print(f"PASS: {len(private_records)} private proof helpers inventoried; audited transitively.")
    print(f"PASS: {len(existing_names)} existing terminal theorems replayed separately.")


if __name__ == "__main__":
    main()
