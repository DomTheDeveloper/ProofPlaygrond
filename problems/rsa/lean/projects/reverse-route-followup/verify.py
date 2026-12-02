#!/usr/bin/env python3
"""Compile the published follow-up sources and audit every new public theorem."""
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
ATLAS = HERE.parent / "reverse-route-atlas"
RSA = HERE.parents[2]
DATA = RSA / "artifacts" / "reverse-route-followup"
BUILD = HERE / ".lake" / "verification"
DEPENDENCIES = [("PrimeFoundation", "BitRouteCore"),
                ("RouteGeometry", "ReverseRoutes"),
                ("Algebra", "ReverseRoutes.Algebra")]
# Public, dependency-ordered inventory: append future modules here.
MODULES = [("SentinelEncoding", "ReverseSentinel"),
           ("PackingCore", "ReverseRoutePacking"),
           ("PackingCertificates", "ReverseRoutePacking"),
           ("FiveBitOptimality", "ReverseRoutePacking"),
           ("SentinelLowerBounds", "ReverseRoutePacking.Sentinel"),
           ("SentinelCertificates", "ReverseRoutePacking.Sentinel"),
           ("TopSentinel", "ReverseRoutePacking.TopSentinel"),
           ("TreeStructure", "ReverseRoutes.Structure"),
           ("PrincipalPartner", "ReverseRoutes.Principal"),
           ("DegreeStructure", "ReverseRoutes.Degree")]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FROZEN_SHA256 = {"DegreeStructure": "526ddc85735b807ca450bb8330e48076feed29b5d2af4d571670cc1ce2a98298",
                 "TopSentinel": "c919a418b9db49240be49410826ef9007aeed4cc08f05d4078bb8aa41919b64f"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|bv_decide)\b")
DECLARATIONS = re.compile(
    r"(?m)^\s*(?:@\[[^\n]*\]\s*)?(?:(private)\s+)?theorem\s+([^\s(:\[]+)")

# Reuse the established nested-comment-aware scanner without changing it.
_spec = importlib.util.spec_from_file_location("atlas_verifier", ATLAS / "verify.py")
_atlas_verifier = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_atlas_verifier)
clean_source = _atlas_verifier.clean_source


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command, *, env, log, timeout, cwd=HERE):
    start = time.perf_counter()
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            capture_output=True, timeout=timeout)
    output = result.stdout + result.stderr
    log.write_text(output)
    elapsed = time.perf_counter() - start
    if result.returncode:
        raise RuntimeError(f"Command failed ({result.returncode}): {command}\n{output}")
    return output, elapsed


def source_info(directory, module, namespace):
    path = directory / (module + ".lean")
    source = path.read_text()
    clean = clean_source(source)
    rejected = FORBIDDEN.search(clean)
    if rejected:
        raise RuntimeError(f"Forbidden proof construct in {path}: {rejected.group()}")
    digest = sha256(path)
    if module in FROZEN_SHA256 and digest != FROZEN_SHA256[module]:
        raise RuntimeError(f"Frozen source hash mismatch: {module}")
    matches = DECLARATIONS.findall(clean)
    public = [(namespace + "." if namespace else "") + name
              for private, name in matches if not private]
    return path, {"module": module, "source_path": str(path.relative_to(RSA)),
                  "source_sha256": digest, "theorem_declarations": len(matches),
                  "public_theorems": public}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--lake", default=None)
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args()
    lean = shutil.which(args.lean) or args.lean
    lean = str(Path(lean).resolve())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.35.0," not in version:
        raise RuntimeError(f"Expected Lean 4.35.0, got {version}")
    lake = args.lake or str(Path(lean).with_name("lake"))
    logs = DATA / "lean-logs"
    logs.mkdir(parents=True, exist_ok=True)
    if BUILD.exists():
        shutil.rmtree(BUILD)
    BUILD.mkdir(parents=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(BUILD)
    env["PATH"] = str(Path(lean).parent) + os.pathsep + env.get("PATH", "")
    reused, rows, names = [], [], []
    for directory, inventory, destination in (
            (ATLAS, DEPENDENCIES, reused),
            (HERE, MODULES + [("ReverseRouteFollowup", "")], rows)):
        for module, namespace in inventory:
            path, row = source_info(directory, module, namespace)
            _, elapsed = run([lean, "-o", str(BUILD / (module + ".olean")), str(path)],
                             env=env, log=logs / (module + ".log"), timeout=args.timeout, cwd=directory)
            row.update(exit_code=0, elapsed_seconds=elapsed)
            destination.append(row)
            if directory == HERE:
                names.extend(row["public_theorems"])
            print(json.dumps({k: v for k, v in row.items() if k != "public_theorems"}), flush=True)
    if len(names) != len(set(names)):
        raise RuntimeError("Duplicate public theorem names in the new-module inventory")
    audit = "import ReverseRouteFollowup\n\n" + "".join("#print axioms " + n + "\n" for n in names)
    (HERE / "Audit.lean").write_text(audit)
    output, audit_time = run([lean, str(HERE / "Audit.lean")], env=env,
                             log=logs / "Audit.log", timeout=args.timeout)
    used = set()
    for group in re.findall(r"depends on axioms:\s*\[([^]]*)\]", output):
        used.update(item.strip() for item in group.split(",") if item.strip())
    if not used <= ALLOWED:
        raise RuntimeError(f"Unapproved axiom dependencies: {used - ALLOWED}")
    audited = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)", output)
    if audited != names:
        raise RuntimeError(f"Axiom-audit coverage mismatch: {len(audited)} outputs for {len(names)} theorems")
    lake_env = dict(env)
    lake_env.pop("LEAN_PATH", None)
    _, lake_time = run([lake, "build"], env=lake_env, log=logs / "lake-build.log",
                       timeout=max(900, args.timeout))
    receipt = {
        "compiler": version,
        "reused_dependency_modules": reused,
        "modules": rows,
        "all_compiled": True,
        "public_theorem_count": len(names),
        "theorem_declaration_count": sum(row["theorem_declarations"] for row in rows),
        "public_axiom_audit_count": len(audited),
        "axiom_dependencies": sorted(used),
        "axiom_audit_elapsed_seconds": audit_time,
        "no_unproved_placeholders": True,
        "forbidden_constructs": ["sorry", "admit", "axiom", "native_decide", "bv_decide"],
        "lake_build": {"exit_code": 0, "elapsed_seconds": lake_time,
                       "log": "lean-logs/lake-build.log"},
        "audit_source_sha256": sha256(HERE / "Audit.lean"),
        "verifier_sha256": sha256(Path(__file__)),
        "reused_scanner_source_sha256": sha256(ATLAS / "verify.py"),
        "public_byline": "Dom the Developer",
        "full_anf_degree_classification": "Complete all-width written proof; not one fully linked Lean theorem.",
        "limitations": [
            "DegreeStructure verifies ANF semantics and conditional degree inductions, not the complete original-map degree theorem.",
            "The modular bit-extraction bridge, affine normalization, pairing-to-parity application, and induction-base links remain written.",
            "No efficient uniform factor selector or complexity lower bound for general factoring is proved.",
            "Finite graph certificates establish only their stated widths and encodings; exploratory search counts are separate measurements."]}
    (DATA / "lean-verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: v for k, v in receipt.items() if k not in {"modules", "reused_dependency_modules"}}, indent=2))


if __name__ == "__main__":
    main()
