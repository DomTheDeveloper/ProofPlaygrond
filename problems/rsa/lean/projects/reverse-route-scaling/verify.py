#!/usr/bin/env python3
"""Compile the exact published scaling sources and audit every new public theorem."""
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
FOLLOWUP = HERE.parent / "reverse-route-followup"
RSA = HERE.parents[2]
DATA = RSA / "artifacts" / "reverse-route-scaling"
BUILD = HERE / ".lake" / "verification"
DEPENDENCIES = [
    (ATLAS, "PrimeFoundation", "BitRouteCore"),
    (ATLAS, "RouteGeometry", "ReverseRoutes"),
    (ATLAS, "Algebra", "ReverseRoutes.Algebra"),
    (FOLLOWUP, "SentinelEncoding", "ReverseSentinel"),
    (FOLLOWUP, "PackingCore", "ReverseRoutePacking"),
    (FOLLOWUP, "PackingCertificates", "ReverseRoutePacking"),
    (FOLLOWUP, "FiveBitOptimality", "ReverseRoutePacking"),
    (FOLLOWUP, "SentinelLowerBounds", "ReverseRoutePacking.Sentinel"),
    (FOLLOWUP, "SentinelCertificates", "ReverseRoutePacking.Sentinel"),
    (FOLLOWUP, "TopSentinel", "ReverseRoutePacking.TopSentinel"),
    (FOLLOWUP, "TreeStructure", "ReverseRoutes.Structure"),
    (FOLLOWUP, "PrincipalPartner", "ReverseRoutes.Principal"),
    (FOLLOWUP, "DegreeStructure", "ReverseRoutes.Degree")]
# Public, dependency-ordered inventory for this publication.
MODULES = [
    ("PrincipalBits", "ReverseRoutes.DegreeBridge"),
    ("FiniteParity", "ReverseRoutes.DegreeBridge"),
    ("PrincipalDegree", "ReverseRoutes.DegreeBridge"),
    ("AffineCoordinates", "ReverseRoutes.DegreeBridge"),
    ("AffineDegree", "ReverseRoutes.DegreeBridge"),
    ("AffineNormalization", "ReverseRoutes.DegreeBridge"),
    ("AffineVector", "ReverseRoutes.DegreeBridge"),
    ("OddPartnerDegree", "ReverseRoutes.DegreeBridge"),
    ("FourBitTopObstruction", "ReverseRouteScaling.FourBit"),
    ("FourBitTopRemedy", "ReverseRouteScaling.FourBit"),
    ("BlockLifting", "ReverseRoutes.BlockLifting"),
    ("BlockFormula", "ReverseRoutes.BlockLifting"),
    ("NewtonPartner", "ReverseRoutes.NewtonPartner")]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|bv_decide)\b")
DECLARATIONS = re.compile(
    r"(?m)^\s*(?:@\[[^\n]*\]\s*)?(?:(private)\s+)?theorem\s+([^\s(:\[]+)")
FROZEN_SHA256 = {'PrimeFoundation': 'e302214353a619b2842d54af1e944f1e85f7acc9d6f1d1435b17747c7d3d45bc', 'RouteGeometry': '597dae807f6adb0e0f40825e1fb74c45efbe79e2fa662bc0067883f94c0fe880', 'Algebra': 'ed42bddada050c9380df73aacab2567df93f1f0e8afdcfe37fa8c93ef2a628ed', 'SentinelEncoding': '36238dd2ee5cbf8def2cce21900e2b826e969c615bdea32a11cfeb28345b1acb', 'PackingCore': '82018f8d27e6ff7df0303461b4ce823d3ffbf465ae9c16cc7c47d091b9a75126', 'PackingCertificates': 'e24ed54ab8a58bbf8606cd1de5cfcea2966aa6eb8b01a6fa6926696f6470cd1f', 'FiveBitOptimality': 'e062e0bb55c9456a66bcff6716f7c65a63f5f85adf81d135713746966433602e', 'SentinelLowerBounds': 'ff1cfca5286623e7effc98365bbf15a9ca74e43de52c2a8bbbef1f32238d27c9', 'SentinelCertificates': 'da91f06892085b16e206a8844c755dcc15d69be6843fab980264f6add8cdb0c6', 'TopSentinel': 'c919a418b9db49240be49410826ef9007aeed4cc08f05d4078bb8aa41919b64f', 'TreeStructure': 'b4942979296df6ac2496dd49ce1f19cc2fdc68e8fc26655d6e32669eb63297a9', 'PrincipalPartner': '83c57832c7dccd0733e6f6e39b09ab8b08b2a9a7dcbb70477bb4afa670a67ce7', 'DegreeStructure': '526ddc85735b807ca450bb8330e48076feed29b5d2af4d571670cc1ce2a98298', 'AffineCoordinates': 'cb2cbea4950fd4febed74c4d16f839c705dd925ba2704d0751256b6baf1e49b1', 'AffineDegree': 'fa3a2d52227f98dcf909a0f48ded178d1b21d94d3dccdbe4d5124bb8ba5b3240', 'AffineNormalization': '24c9007ac2295f0c462c4dfc76e127c3cf019e4493494ba563046b30fbd52887', 'AffineVector': 'e507e72446c01582d14ffb4a3d4332252ff1c0b518266452b7d5e55e52edcac1', 'BlockFormula': '70c88e5b67032f7d43ab4cae62a4d94188d3fd58c73c5b627bd9758f0547f291', 'BlockLifting': 'b5d056331300aa01877051eb0eb326aa4bda5d6ca05a0f8d9296bb3347fd1a99', 'FiniteParity': 'e4e8cd2d30bdfe4d491ec6c004e312cad220b555ddba77705fb207b172293ac6', 'FourBitTopObstruction': '465bf1ab12a05a20676b980540372971f2f963ff72d1b29b66dc576cc443c10b', 'FourBitTopRemedy': 'f5469a1c486ae8a2b71fcdfa4fe0c92495427652afa5f62e4402f90b4bff681f', 'NewtonPartner': '9d08984e7491cb09cfa44ee8b2d900e29b1e7d615519d26e375ac237bee0fafc', 'OddPartnerDegree': '950b756e67ab7096a5abeea1ab912af98b0788bdeb8ea9baf0de48cf32b7f491', 'PrincipalBits': '8b093f048cd8f40299eb469ea6df3cc2e9c0e17c1e8c980cb50dbfdb729cf0fd', 'PrincipalDegree': 'fd610ac20b8d9fddeb888690da3a0264ce635a140d3e6747170b74e68d33be21', 'ReverseRouteScaling': '26fd156e76518a24f6ae9f2b2f947c43d9da41323c57e69097f93a676c96e903'}

# Reuse the established nested-comment-aware scanner without editing old sources.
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
    clean = clean_source(path.read_text())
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
    lean = str(Path(shutil.which(args.lean) or args.lean).resolve())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.35.0," not in version:
        raise RuntimeError(f"Expected Lean 4.35.0, got {version}")
    lake = args.lake or str(Path(lean).with_name("lake"))
    logs = DATA / "lean-logs"
    logs.mkdir(parents=True, exist_ok=True)
    if BUILD.exists():
        shutil.rmtree(BUILD)
    BUILD.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(BUILD))
    env["PATH"] = str(Path(lean).parent) + os.pathsep + env.get("PATH", "")
    reused, rows, names = [], [], []
    inventory = DEPENDENCIES + [(HERE, m, ns) for m, ns in MODULES]
    inventory += [(HERE, "ReverseRouteScaling", "")]
    for directory, module, namespace in inventory:
        path, row = source_info(directory, module, namespace)
        output, elapsed = run([lean, "-o", str(BUILD / (module + ".olean")), str(path)],
            env=env, log=logs / (module + ".log"), timeout=args.timeout, cwd=directory)
        row.update(exit_code=0, elapsed_seconds=elapsed, warning_count=output.count("warning:"))
        if directory == HERE:
            rows.append(row)
            names.extend(row["public_theorems"])
        else:
            reused.append(row)
        print(json.dumps({k: v for k, v in row.items() if k != "public_theorems"}), flush=True)
    if len(names) != 196 or len(names) != len(set(names)):
        raise RuntimeError(f"Expected 196 distinct new public theorems; found {len(names)}")
    audit = "import ReverseRouteScaling\n\n" + "".join("#print axioms " + n + "\n" for n in names)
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
    lake_output, lake_time = run([lake, "build"], env=lake_env,
        log=logs / "lake-build.log", timeout=max(900, args.timeout))
    # Confirm the normal Lake build did not alter any frozen source.
    for directory, module, namespace in inventory:
        source_info(directory, module, namespace)
    receipt = {
        "compiler": version,
        "reused_dependency_modules": reused,
        "modules": rows,
        "all_compiled": True,
        "clean_source_build": True,
        "public_theorem_count": len(names),
        "theorem_declaration_count": sum(row["theorem_declarations"] for row in rows),
        "public_axiom_audit_count": len(audited),
        "axiom_dependencies": sorted(used),
        "axiom_audit_elapsed_seconds": audit_time,
        "source_warning_count": sum(row["warning_count"] for row in rows + reused),
        "no_unproved_placeholders": True,
        "forbidden_constructs": ["sorry", "admit", "axiom", "native_decide", "bv_decide"],
        "lake_build": {"exit_code": 0, "elapsed_seconds": lake_time,
                       "warning_count": lake_output.count("warning:"),
                       "log": "lean-logs/lake-build.log"},
        "audit_source_sha256": sha256(HERE / "Audit.lean"),
        "verifier_sha256": sha256(Path(__file__)),
        "reused_scanner_source_sha256": sha256(ATLAS / "verify.py"),
        "public_byline": "Dom the Developer",
        "full_anf_degree_classification": "End-to-end kernel-checked theorem for the original odd modular partner, for every odd integer N and every width k >= 3.",
        "main_degree_theorem": "ReverseRoutes.DegreeBridge.oddPartner_degree_all_width",
        "large_width_corollary": "ReverseRoutes.DegreeBridge.oddPartner_degree_8192",
        "component_public_theorem_counts": {"degree": 128, "four_bit_obstruction_and_remedy": 37, "block_lifting_and_newton": 31},
        "limitations": [
            "The partner map takes one odd operand as input; no efficient uniform factor selector from N alone is proved.",
            "Modular compatibility alone does not enforce the exact integer factor equation or a desired factor-size range.",
            "The four-bit graph optimum is specific to the stated encoding and vertex-disjoint route model.",
            "The Newton cost theorem is an algebraic work recurrence under its stated multiplication-cost hypotheses; empirical timings are separately measured.",
            "Large Boolean degree is not a lower bound for general factoring algorithms or arithmetic circuits."]}
    (DATA / "lean-verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: v for k, v in receipt.items() if k not in {"modules", "reused_dependency_modules"}}, indent=2))


if __name__ == "__main__":
    main()
