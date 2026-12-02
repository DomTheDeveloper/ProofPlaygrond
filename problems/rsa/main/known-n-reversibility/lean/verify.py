#!/usr/bin/env python3
"""Targeted local Lean compilation and terminal axiom audit.

Public byline: Dom the Developer.
This command never installs dependencies, accesses the network, or dispatches CI.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.35.0"
EXPECTED_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("KNOWN_N_LEAN_BIN", "lean"))
    parser.add_argument("--mathlib", default=os.environ.get("KNOWN_N_MATHLIB_DIR"))
    args = parser.parse_args()
    if not args.mathlib:
        parser.error("provide --mathlib PATH to an existing, built mathlib v4.35.0 checkout")
    mathlib = Path(args.mathlib).resolve()
    toolchain = (mathlib / "lean-toolchain").read_text().strip()
    if toolchain != EXPECTED_TOOLCHAIN:
        raise SystemExit(f"mathlib toolchain mismatch: {toolchain}")
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.35.0," not in version or EXPECTED_COMMIT not in version:
        raise SystemExit(f"Lean executable is not the exact pinned release: {version}")

    sources = [ROOT / "KnownNReversibility.lean", ROOT / "Audit.lean"]
    forbidden = re.compile(
        r"\b(?:sorry|admit|native_decide|unsafe)\b|"
        r"\bLean\.(?:trustCompiler|ofReduce|ofReduceBool)\b|^\s*axiom\s", re.M
    )
    for source in sources:
        if forbidden.search(source.read_text()):
            raise SystemExit(f"forbidden construct in {source.name}")

    theorem_names = re.findall(r"^theorem\s+(\w+)", sources[0].read_text(), re.M)
    audit_text = sources[1].read_text()
    if any(f"#print axioms KnownNReversibility.{name}" not in audit_text for name in theorem_names):
        raise SystemExit("Audit.lean does not cover every theorem")

    build = ROOT / ".verification-build"
    build.mkdir(exist_ok=True)
    paths = [build, ROOT, mathlib / ".lake/build/lib/lean"]
    packages = mathlib / ".lake/packages"
    if packages.exists():
        paths += sorted(p / ".lake/build/lib/lean" for p in packages.iterdir()
                        if (p / ".lake/build/lib/lean").is_dir())
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    transcript = [version, f"mathlib toolchain: {toolchain}", ""]
    outputs = []
    for source in sources:
        result = subprocess.run(
            [args.lean, "-o", str(build / (source.stem + ".olean")), str(source)],
            cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            check=False,
        )
        transcript += [f"=== {source.name} ===", result.stdout, f"exit code: {result.returncode}", ""]
        outputs.append(result.stdout)
        (ROOT / "verification.log").write_text("\n".join(transcript))
        if result.returncode or re.search(r"\bwarning:", result.stdout):
            raise SystemExit(f"targeted compilation failed or warned: {source.name}")

    audit_output = outputs[-1]
    dependencies = set()
    for group in re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit_output):
        dependencies.update(x.strip() for x in group.split(",") if x.strip())
    if dependencies - ALLOWED_AXIOMS:
        raise SystemExit(f"unexpected axiom dependency: {sorted(dependencies - ALLOWED_AXIOMS)}")
    audited_names = set(re.findall(r"'KnownNReversibility\.([^']+)'", audit_output))
    if audited_names != set(theorem_names):
        raise SystemExit("terminal audit output does not cover the exact theorem set")

    own_files = [*sources, ROOT / "lean-toolchain", ROOT / "lakefile.lean", ROOT / "verify.py"]
    imports = re.findall(r"^import\s+(\S+)", sources[0].read_text(), re.M)
    imported_sources = {module: mathlib / (module.replace(".", "/") + ".lean") for module in imports}
    receipt = {
        "status": "passed",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "public_byline": "Dom the Developer",
        "lean_version": version,
        "lean_toolchain": EXPECTED_TOOLCHAIN,
        "lean_commit": EXPECTED_COMMIT,
        "mathlib_release": "v4.35.0",
        "mathlib_lean_toolchain": toolchain,
        "mathlib_source_revision_note": "Release sources supplied locally; direct imported source hashes recorded below.",
        "targeted_modules": [p.stem for p in sources],
        "public_theorem_count": len(theorem_names),
        "audited_theorems": theorem_names,
        "axiom_dependencies_union": sorted(dependencies),
        "forbidden_construct_scan": "passed",
        "warnings": 0,
        "formal_scope": [
            "Quotient-controlled XOR involution, erasure, and recovery",
            "Partner involution on a commutative group",
            "Translated-partner inverse witnesses in a commutative ring",
            "Denominator-cleared orbit polynomial identity and displacement numerator",
            "General factor-gap signatures and square discriminant identity",
            "Explicit 2x2 matrix multiplication, powers, and dyadic coefficient representation",
            "Exact power-of-two divisibility and odd part of the dyadic coefficient",
            "Public-seed residue coverage for all pairs of odd natural operands",
            "Narrow-interval congruence uniqueness and exact product-window certificate",
            "Completeness and length of finite reverse-boundary candidate lists",
        ],
        "not_formalized": [
            "Full modular orbit classification and orbit cardinality theorem",
            "All modular transition-domain and residue-to-reachability connections",
            "Bit-complexity bounds or polynomial-time factor selection",
        ],
        "source_sha256": {p.name: sha256(p) for p in own_files},
        "direct_mathlib_import_sha256": {module: sha256(path) for module, path in imported_sources.items()},
    }
    (ROOT / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "theorems": len(theorem_names),
                      "axioms": sorted(dependencies), "receipt": "verification.json"}))


if __name__ == "__main__":
    main()
