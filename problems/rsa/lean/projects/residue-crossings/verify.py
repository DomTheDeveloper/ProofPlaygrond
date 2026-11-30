#!/usr/bin/env python3
"""Build the project, audit every declaration, and write reproducible receipts."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import time
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
RECEIPTS = ROOT / "receipts"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(command: list[str], name: str) -> tuple[str, float]:
    start = time.perf_counter()
    proc = subprocess.run(command, cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    elapsed = time.perf_counter() - start
    (RECEIPTS / name).write_text(proc.stdout)
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit(proc.returncode)
    return proc.stdout, elapsed


def main() -> None:
    RECEIPTS.mkdir(exist_ok=True)
    declarations = []
    for path in sorted((ROOT / "Crossings").glob("*.lean")):
        for match in re.finditer(r"^(theorem|lemma|def|abbrev)\s+(\w+)",
                                 path.read_text(), re.MULTILINE):
            declarations.append({"kind": match[1], "name": "Crossings." + match[2],
                                 "file": str(path.relative_to(ROOT))})
    audit = "import Crossings\n\n" + "\n".join(
        "#print axioms " + item["name"] for item in declarations) + "\n"
    (ROOT / "Audit.lean").write_text(audit)
    (ROOT / "THEOREMS.tsv").write_text("kind\tname\tfile\n" + "".join(
        f'{item["kind"]}\t{item["name"]}\t{item["file"]}\n'
        for item in declarations))

    version = subprocess.check_output(["lake", "env", "lean", "--version"],
                                      cwd=ROOT, text=True).strip()
    build, build_seconds = run(["lake", "build"], "build.txt")
    audit_output, audit_seconds = run(["lake", "env", "lean", "Audit.lean"], "axioms.txt")
    dependencies = set()
    for block in re.findall(r"depends on axioms:\s*\[(.*?)\]", audit_output, re.DOTALL):
        dependencies.update(x.strip() for x in block.split(",") if x.strip())
    unexpected = dependencies - ALLOWED_AXIOMS
    if unexpected:
        raise SystemExit(f"Unexpected axiom dependencies: {sorted(unexpected)}")
    missing = [item["name"] for item in declarations if f"'{item['name']}'" not in audit_output]
    if missing:
        raise SystemExit(f"Missing audit entries: {missing}")
    for path in (ROOT / "Crossings").glob("*.lean"):
        source = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.DOTALL)
        source = re.sub(r"--[^\n]*", "", source)
        if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s", source, re.MULTILINE):
            raise SystemExit(f"Forbidden proof placeholder or axiom in {path.name}")

    file_paths = [ROOT / "Crossings.lean", ROOT / "Audit.lean", ROOT / "lakefile.toml",
                  ROOT / "lean-toolchain", ROOT / "lake-manifest.json"]
    file_paths += sorted((ROOT / "Crossings").glob("*.lean"))
    sha256 = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in file_paths}
    cpu_model = "unknown"
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.exists():
        for line in cpuinfo.read_text().splitlines():
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    receipt = {
        "status": "passed",
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "compiler": version,
        "mathlib_commit": mathlib["rev"],
        "module_count": len(list((ROOT / "Crossings").glob("*.lean"))),
        "theorem_count": sum(x["kind"] in {"theorem", "lemma"} for x in declarations),
        "definition_and_equivalence_count": sum(x["kind"] in {"def", "abbrev"} for x in declarations),
        "audited_declaration_count": len(declarations),
        "axioms": sorted(dependencies),
        "custom_axioms": [],
        "placeholders": [],
        "native_decide_used": False,
        "build_seconds": round(build_seconds, 6),
        "audit_seconds": round(audit_seconds, 6),
        "timing_scope": "Measured incremental project build and complete axiom audit; excludes toolchain download, dependency checkout, cache download, and prior module compilation. These are validation timings, not factoring-algorithm benchmarks.",
        "hardware": {"cpu_model": cpu_model, "logical_cpus_reported": os.cpu_count(),
                     "architecture": platform.machine(), "platform": platform.platform()},
        "source_sha256": sha256,
        "build_log": "receipts/build.txt",
        "axiom_log": "receipts/axioms.txt"
    }
    (RECEIPTS / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: receipt[k] for k in ["status", "compiler", "mathlib_commit",
          "module_count", "theorem_count", "definition_and_equivalence_count",
          "audited_declaration_count", "axioms", "build_seconds", "audit_seconds"]}, indent=2))


if __name__ == "__main__":
    main()
