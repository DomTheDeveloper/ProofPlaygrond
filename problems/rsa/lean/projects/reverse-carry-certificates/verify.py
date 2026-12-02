#!/usr/bin/env python3
"""Build the exact project sources and audit every project theorem dependency."""

from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
MODULES = {
    "CarryAlgebra": "ReverseCarryCertificates",
    "CarrySpacing": "ReverseCarryCertificates",
    "FloorSumNormalization": "ReverseRoutes.CompressedCount",
    "FloorSumRecurrence": "ReverseRoutes.CompressedCount",
    "EuclideanDescent": "ReverseCarryCertificates",
    "FloorSumEvaluator": "ReverseRoutes.CompressedCount",
    "FloorSumCost": "ReverseRoutes.CompressedCount",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|unsafe|native_decide|bv_decide|sorryAx|"
    r"Lean\.trustCompiler|Lean\.ofReduce(?:Bool)?)\b"
)
DECLARATIONS = re.compile(
    r"(?m)^\s*(?:@\[[^\n]*\]\s*)?(?:(private)\s+)?(?:theorem|lemma)\s+([^\s(:\[]+)"
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_inventory():
    scanner_path = HERE.parents[1] / "source_scan.py"
    spec = importlib.util.spec_from_file_location("published_lean_scanner", scanner_path)
    scanner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scanner)
    rows, public = [], []
    for path in sorted(HERE.glob("*.lean")):
        clean = scanner.clean_source(path.read_text())
        rejected = FORBIDDEN.search(clean)
        if rejected:
            raise RuntimeError(f"Forbidden proof construct in {path.name}: {rejected.group()}")
        declarations = DECLARATIONS.findall(clean)
        names = []
        if path.stem in MODULES:
            names = [MODULES[path.stem] + "." + name
                     for private, name in declarations if not private]
            if not names:
                raise RuntimeError(f"No public theorem found in {path.name}")
        elif declarations:
            raise RuntimeError(f"Unregistered mathematical module: {path.name}")
        public.extend(names)
        rows.append({"file": path.name, "sha256": digest(path),
                     "source_theorem_declarations": len(declarations),
                     "public_theorems": names})
    expected = {name + ".lean" for name in MODULES}
    if not expected <= {row["file"] for row in rows}:
        raise RuntimeError("A mathematical module is missing from the source inventory")
    if len(public) != len(set(public)):
        raise RuntimeError("Duplicate public theorem names")
    return rows, public, {"file": str(scanner_path.relative_to(HERE.parents[1])),
                          "sha256": digest(scanner_path)}


def run(command, env, log, timeout):
    started = time.perf_counter()
    with log.open("w") as stream:
        process = subprocess.Popen(command, cwd=HERE, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, text=True)
        try:
            exit_code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired as exc:
            process.kill()
            process.wait()
            stream.write(f"\nVERIFIER_TIMEOUT after {timeout} seconds\n")
            stream.flush()
            raise RuntimeError(f"Verification timed out; partial output preserved in {log}") from exc
    output = log.read_text()
    row = {"command": command, "exit_code": exit_code,
           "elapsed_seconds": time.perf_counter() - started,
           "warning_count": output.count("warning:"),
           "log": str(log.relative_to(HERE))}
    if exit_code or row["warning_count"]:
        raise RuntimeError(f"Verification command failed or warned: {command}\n{output}")
    return output, row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--lake")
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args()
    lean = str(Path(shutil.which(args.lean) or args.lean).resolve())
    lake = args.lake or str(Path(lean).with_name("lake"))
    compiler = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.35.0," not in compiler:
        raise RuntimeError(f"Expected the pinned Lean 4.35.0 compiler: {compiler}")
    before, public, scanner = source_inventory()
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"
    env["PATH"] = str(Path(lean).parent) + os.pathsep + env.get("PATH", "")
    logs = HERE / "verification-logs"
    logs.mkdir(exist_ok=True)
    _, build = run([lake, "--wfail", "build", "ReverseCarryCertificates"],
                   env, logs / "build.log", args.timeout)
    output, audit = run([lake, "env", "lean", "Audit.lean"],
                        env, logs / "axioms.log", args.timeout)
    audited, used = {}, set()
    for name, dependencies in re.findall(r"AUDIT ([^:\n]+):\s*\[([^]]*)\]", output):
        axioms = {value.strip() for value in dependencies.split(",") if value.strip()}
        if name in audited:
            raise RuntimeError(f"Duplicate audit result: {name}")
        if not axioms <= ALLOWED:
            raise RuntimeError(f"Unapproved dependencies for {name}: {axioms - ALLOWED}")
        audited[name] = sorted(axioms)
        used.update(axioms)
    match = re.search(r"AUDIT_COMPLETE (\d+) theorem constants", output)
    if not match or int(match[1]) != len(audited):
        raise RuntimeError("Incomplete theorem-constant audit")
    missing = set(public) - set(audited)
    if missing:
        raise RuntimeError(f"Public theorems omitted from audit: {sorted(missing)}")
    after, after_public, after_scanner = source_inventory()
    if before != after or public != after_public or scanner != after_scanner:
        raise RuntimeError("Proof sources changed during verification")
    receipt = {
        "compiler": compiler,
        "public_byline": "Dom the Developer",
        "source_modules": before,
        "public_theorem_count": len(public),
        "audited_theorem_constant_count": len(audited),
        "public_audit_coverage_complete": True,
        "axiom_dependencies": sorted(used),
        "source_hashes_unchanged": True,
        "forbidden_source_constructs_absent": True,
        "build": build,
        "audit": audit,
        "public_theorem_axioms": {name: audited[name] for name in public},
        "scanner": scanner,
        "verifier_sha256": digest(Path(__file__)),
        "scope": "Exact carry certificates, finite gcd-compressed carry counts, "
                 "Euclidean floor-sum identities and evaluator correctness, "
                 "and a Euclidean division-stage bound.",
        "limitations": [
            "No polynomial-cost global selector of an ordinary factor from N alone is proved.",
            "A bound inside one residue cell does not bound the number of cells visited.",
            "The Euclidean stage count does not charge bit operations within a division.",
            "The verified Lean evaluator is not a proof about a separately published Python implementation.",
        ],
    }
    (HERE / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"public_theorems": len(public),
                      "audited_theorem_constants": len(audited),
                      "axioms": sorted(used), "all_passed": True}, indent=2))


if __name__ == "__main__":
    main()
