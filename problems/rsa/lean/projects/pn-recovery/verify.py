#!/usr/bin/env python3
"""Build and axiom-audit the PN recovery project. By Dom the Developer."""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RECEIPTS = ROOT / "receipts"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB_REVISION = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def code_only(text: str) -> str:
    """Erase comments and string contents, preserving source line numbers."""
    out: list[str] = []
    i = depth = 0
    quoted = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted:
            if text[i] == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            else:
                if text[i] == '"':
                    quoted = False
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.extend(" " * (end - i))
            i = end
        elif text[i] == '"':
            quoted = True
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    if depth or quoted:
        raise ValueError("Unterminated comment or string")
    return "".join(out)


def source_files() -> list[Path]:
    return [ROOT / "PnScaling.lean", ROOT / "PnCycles.lean"] + sorted(
        (ROOT / "PNRecovery").glob("*.lean")
    )


def collect_declarations(files: list[Path]) -> list[dict]:
    rows = []
    forbidden = re.compile(
        r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|trustCompiler|"
        r"ofReduceBool|implemented_by|extern)\b|\bdecide\s*\+\s*native\b"
    )
    for path in files:
        clean = code_only(path.read_text())
        hit = forbidden.search(clean)
        if hit:
            raise ValueError(f"Forbidden source token {hit.group()} in {path.name}")
        namespaces: list[str] = []
        for lineno, line in enumerate(clean.splitlines(), 1):
            start = re.match(r"\s*namespace\s+(\S+)", line)
            finish = re.match(r"\s*end\s+(\S+)", line)
            if start:
                namespaces.append(start[1])
            elif finish and namespaces and finish[1] == namespaces[-1]:
                namespaces.pop()
            match = re.match(
                r"\s*((?:(?:private|protected|noncomputable)\s+)*)"
                r"(theorem|lemma|def|abbrev)\s+([^\s:({]+)", line
            )
            if match:
                if not namespaces:
                    raise ValueError(f"Declaration outside a namespace: {path}:{lineno}")
                rows.append({
                    "source": path.relative_to(ROOT).as_posix(),
                    "line": lineno,
                    "kind": match[2],
                    "visibility": "private" if "private" in match[1] else "public",
                    "name": ".".join(namespaces + [match[3]]),
                })
    public_names = [r["name"] for r in rows if r["visibility"] == "public"]
    if len(public_names) != len(set(public_names)):
        raise ValueError("Duplicate public declaration name")
    return rows


def hashes(paths: list[Path]) -> dict[str, str]:
    return {
        p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in paths
    }


def run(command: list[str], logfile: str) -> str:
    print("Running " + " ".join(command), flush=True)
    with (RECEIPTS / logfile).open("w") as log:
        result = subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
    text = (RECEIPTS / logfile).read_text()
    if result.returncode:
        print(text[-18000:], file=sys.stderr)
        raise RuntimeError(f"Exit {result.returncode}: {' '.join(command)}")
    return text


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="Remove this project's build outputs first")
    args = parser.parse_args()
    RECEIPTS.mkdir(exist_ok=True)
    (RECEIPTS / "verification.json").write_text(json.dumps({"status": "in_progress"}) + "\n")
    files = source_files()
    rows = collect_declarations(files)
    public = [r for r in rows if r["visibility"] == "public"]
    theorem_rows = [r for r in public if r["kind"] in {"theorem", "lemma"}]
    aggregate = "module\n\n" + "".join(
        "public import " + p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".") + "\n"
        for p in files
    )
    (ROOT / "PNRecovery.lean").write_text(aggregate)
    audit = "module\nimport PNRecovery\n\n" + "".join(
        f"#print axioms {r['name']}\n" for r in public
    )
    (ROOT / "Audit.lean").write_text(audit)
    columns = ["source", "line", "kind", "visibility", "name"]
    (ROOT / "declarations.tsv").write_text("\t".join(columns) + "\n" + "".join(
        "\t".join(str(row[col]) for col in columns) + "\n" for row in rows
    ))
    tracked = files + [ROOT / name for name in [
        "PNRecovery.lean", "Audit.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "verify.py"
    ]]
    initial = hashes(tracked)
    if args.fresh:
        shutil.rmtree(ROOT / ".lake" / "build", ignore_errors=True)
    version = run(["lake", "env", "lean", "--version"], "toolchain.txt").strip()
    if "version 4.35.0" not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    dependency = ROOT / ".lake" / "packages" / "mathlib"
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=dependency, text=True).strip()
    if revision != MATHLIB_REVISION:
        raise ValueError(f"Unexpected Mathlib revision: {revision}")
    run(["lake", "build"], "build.txt")
    axiom_text = run(["lake", "env", "lean", "Audit.lean"], "axioms.txt")
    observed: dict[str, list[str]] = {}
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", axiom_text):
        observed[match[1]] = sorted(x.strip() for x in match[2].split(",") if x.strip())
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", axiom_text):
        observed[match[1]] = []
    expected = {r["name"] for r in public}
    if set(observed) != expected:
        raise ValueError(f"Audit coverage mismatch: missing={expected-set(observed)}, extra={set(observed)-expected}")
    union = set().union(*(set(v) for v in observed.values()))
    if union - ALLOWED_AXIOMS:
        raise ValueError(f"Unexpected axioms: {union-ALLOWED_AXIOMS}")
    if hashes(tracked) != initial:
        raise ValueError("Sources changed during verification")
    manifest = {
        "status": "passed",
        "completed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "lean": version,
        "mathlib_revision": revision,
        "fresh_project_build": args.fresh,
        "proof_modules": len(files),
        "public_theorems_audited": len(theorem_rows),
        "public_definitions_audited": len(public) - len(theorem_rows),
        "private_theorems": sum(r["visibility"] == "private" and r["kind"] in {"theorem", "lemma"} for r in rows),
        "observed_axioms": sorted(union),
        "source_hashes": initial,
        "declaration_axioms": observed,
        "commands": ["lake env lean --version", "lake build", "lake env lean Audit.lean"],
        "question_module_definitions": [r["name"] for r in public if r["source"] == "PNRecovery/Questions.lean"],
        "scope": "Correctness theorems and finite certificates. No unconditional classical polynomial-bit-time factorization theorem or complete solver runtime theorem is asserted.",
    }
    (RECEIPTS / "verification.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"PASS: {len(files)} modules, {len(theorem_rows)} public theorems, "
          f"{len(public)-len(theorem_rows)} public definitions; axioms {sorted(union)}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        RECEIPTS.mkdir(exist_ok=True)
        (RECEIPTS / "verification.json").write_text(json.dumps({
            "status": "failed", "error": str(exc)
        }, indent=2) + "\n")
        raise
