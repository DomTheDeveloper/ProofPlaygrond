#!/usr/bin/env python3
"""Verify the frontier extension, explicitly reusing hash-matched baseline objects.

By Dom the Developer. `prepare` invokes no compiler. `verify` validates the two
builders' source/object receipts, compiles better and Master, and audits every
current public theorem in the Master import closure. Baseline and external
package objects are reused, not freshly rebuilt. Private helpers are compiled;
their axiom dependencies are included transitively in the public theorem audit.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

NEW = ("Research.ContractionCover", "Research.PolynomialLBridge")
CHANGED = ("better", "Master")
TARGETS = NEW + CHANGED
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = {"Init", "Std", "Lean", "Lake", "Mathlib", "Aesop", "Batteries", "Qq",
            "ProofWidgets", "Plausible", "LeanSearchClient", "ImportGraph", "Cli"}
FORBIDDEN = r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b|Lean\.(trustCompiler|ofReduceBool|ofReduce)\b|debug\.skipKernelTC"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(path.suffix + ".tmp")
    temp.write_text(json.dumps(data, indent=2) + "\n")
    temp.replace(path)

def modpath(root, name, suffix):
    return root / (name.replace(".", "/") + suffix)

def baseline_check(root, objects, helper):
    path = root / "audit/master/verification.json"
    baseline = json.loads(path.read_text())
    require(baseline.get("success") is True and baseline.get("status") == "verified", "Unverified baseline")
    require(baseline.get("axiom_audit") == "passed" and baseline.get("exact_audit_name_coverage") is True,
            "Baseline lacks a complete axiom audit")
    require(set(baseline.get("observed_axioms", [])) <= ALLOWED, "Unexpected baseline axioms")
    pin = (root / "lean-toolchain").read_text().strip()
    require(pin == baseline["toolchain_pin"] == "leanprover/lean4:v4.35.0", "Toolchain mismatch")
    rows = {r["module"]: r for r in baseline["modules"]}
    require(len(rows) == len(baseline["modules"]) and set(CHANGED) <= rows.keys(), "Invalid baseline inventory")
    records = []
    for name, row in rows.items():
        src, obj = modpath(root, name, ".lean"), modpath(objects, name, ".olean")
        require(src.is_file() and obj.is_file(), f"Missing source/object: {name}")
        require(row["exit_code"] == 0 and sha(obj) == row["object_sha256"], f"Object mismatch: {name}")
        if name not in CHANGED:
            require(sha(src) == row["sha256"], f"Unplanned source change: {name}")
            require(not set(helper.imports(src.read_text())) & set(CHANGED), f"Changed import needs rebuild: {name}")
        for dep, expected in row.get("local_dependency_objects", {}).items():
            require(dep in rows and rows[dep]["object_sha256"] == expected and
                    sha(modpath(objects, dep, ".olean")) == expected, f"Dependency mismatch: {name}->{dep}")
        require(not re.search(FORBIDDEN, helper.without_comments(src.read_text())), f"Forbidden construct: {name}")
        records.append({"module": name, "source_sha256": sha(src), "baseline_source_sha256": row["sha256"],
                        "object_sha256": sha(obj), "verification": "excluded_from_reuse_pending_rebuild" if name in CHANGED
                        else "hash_matched_baseline_reuse_not_fresh_compilation"})
    deps = []
    for value in baseline["dependency_paths"]:
        for item in value.split(os.pathsep):
            if item and Path(item).resolve() != objects.resolve() and item not in deps:
                require(Path(item).is_dir(), f"Missing package cache: {item}")
                deps.append(item)
    return baseline, {"receipt_path": str(path), "receipt_sha256": sha(path), "object_root": str(objects),
                      "modules": records, "reused_count": len(rows)-len(CHANGED), "external_dependency_paths": deps,
                      "external_cache_scope": "Baseline package paths reused; no independent package rebuild or recertification."}

def source_closure(root, baseline, helper, complete):
    permitted = {r["module"] for r in baseline["modules"]} | set(NEW)
    seen, ordered = set(), []
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        src = modpath(root, name, ".lean")
        if not src.exists():
            if name in NEW and not complete:
                return
            require(name.split(".")[0] in EXTERNAL, f"Missing local import: {name}")
            return
        require(name in permitted, f"Unexpected local module: {name}")
        require(not re.search(FORBIDDEN, helper.without_comments(src.read_text())), f"Forbidden construct: {name}")
        for dep in helper.imports(src.read_text()):
            visit(dep)
        ordered.append(name)
    visit("Master")
    if complete:
        require(set(TARGETS) <= set(ordered), "Master does not import the entire extension")
    return ordered

def builder_check(root, build, name, compiler):
    receipt_path = build / "receipts" / (name + ".json")
    row = json.loads(receipt_path.read_text())
    src, obj = modpath(root, name, ".lean"), modpath(build, name, ".olean")
    require(row.get("module") == name and row.get("status") == "compiled" and row.get("exit_code") == 0,
            f"Builder did not report success: {name}")
    require(row["compiler"] == compiler and row["source_sha256"] == sha(src) and row["object_sha256"] == sha(obj),
            f"Builder compiler/source/object mismatch: {name}")
    require(Path(row["source_path"]).resolve() == src.resolve() and Path(row["object_path"]).resolve() == obj.resolve(),
            f"Builder paths mismatch: {name}")
    command = row.get("command")
    require(isinstance(command, list) and command, f"Missing builder command: {name}")
    require("-j1" in command and "-o" in command,
            f"Builder command lacks the pinned compilation settings: {name}")
    output_index = command.index("-o") + 1
    require(output_index < len(command) and Path(command[output_index]).resolve() == obj.resolve(),
            f"Builder command output mismatch: {name}")
    command_source = Path(command[-1])
    if not command_source.is_absolute():
        command_source = Path(row.get("cwd", str(root))) / command_source
    require(command_source.resolve() == src.resolve(), f"Builder command source mismatch: {name}")
    log = Path(row["log_path"])
    require(log.is_file() and not re.search(r"\b(?:warning|error):", log.read_text()),
            f"Builder log contains a warning/error or is missing: {name}")
    for suffix in (".private", ".server"):
        sidecar = Path(str(obj)+suffix)
        if sidecar.exists():
            hashes = row.get("sidecar_sha256", {})
            require(hashes.get(str(sidecar), hashes.get(sidecar.name)) == sha(sidecar), f"Sidecar mismatch: {sidecar}")
    return {**row, "receipt_sha256": sha(receipt_path), "log_sha256": sha(log),
            "warnings_as_errors_flag": "-DwarningAsError=true" in command,
            "diagnostic_check": "captured_successful_log_contains_no_warning_or_error_diagnostics",
            "verification": "successful_builder_receipt_hash_matched_not_recompiled_by_verifier"}

def import_view(build, objects, baseline):
    """Lean selects namespace roots, so expose one complete local-object tree."""
    view = build.with_name(build.name + "-imports")
    names = {row["module"] for row in baseline["modules"]} | set(NEW)
    records, expected = [], set()
    for name in sorted(names):
        target = modpath(build if name in TARGETS else objects, name, ".olean")
        for suffix in ("", ".private", ".server"):
            source = Path(str(target) + suffix)
            if suffix and not source.exists():
                continue
            link = Path(str(modpath(view, name, ".olean")) + suffix)
            expected.add(link)
            link.parent.mkdir(parents=True, exist_ok=True)
            if link.exists() or link.is_symlink():
                require(link.is_symlink() and link.resolve() == source.resolve(),
                        f"Unexpected import-view entry: {link}")
            else:
                link.symlink_to(source)
            records.append({"module": name, "import_path": str(link), "object_path": str(source),
                            "classification": "new_or_changed_object" if name in TARGETS
                            else "hash_matched_baseline_object"})
    require(all(path.is_dir() or path in expected for path in view.rglob("*")),
            "Unexpected file in the local import view")
    return view, records

def resume_successes(path, receipt, root, build, objects, view):
    previous = json.loads(path.read_text())
    for key in ("compiler", "compiler_sha256", "baseline", "builder_modules", "source_sha256"):
        require(previous[key] == receipt[key], f"Prior successful compilation input changed: {key}")
    local_paths = {str(build), str(objects), str(view)}
    require([p for p in previous["dependency_paths"] if p not in local_paths] ==
            receipt["baseline"]["external_dependency_paths"], "Prior package paths differ")
    successful = {}
    for row in previous["fresh_compilation"] + previous.get("resumed_compilation", []):
        if row["exit_code"] != 0 or row.get("timed_out"):
            continue
        name = row["module"]
        require(name in CHANGED and name not in successful, "Invalid prior successful module")
        require(row["source_sha256"] == receipt["source_sha256"][name] and
                row["object_sha256"] == sha(modpath(build, name, ".olean")), f"Prior result changed: {name}")
        require(sha(row["log_path"]) == row["log_sha256"], f"Prior compilation log changed: {name}")
        require(all(Path(p).is_file() and sha(p) == h for p, h in row["sidecar_sha256"].items()),
                f"Prior sidecar changed: {name}")
        successful[name] = {**row, "verification": "prior_successful_compilation_hash_revalidated_not_recompiled",
                            "prior_receipt_path": str(path), "prior_receipt_sha256": sha(path)}
    return successful

def run(command, root, env, log, timeout):
    started = time.monotonic()
    print("START", " ".join(command), flush=True)
    with log.open("w") as output:
        child = subprocess.Popen(command, cwd=root, env=env, stdout=output, stderr=subprocess.STDOUT, start_new_session=True)
        timed_out = False
        while child.poll() is None:
            left = timeout-(time.monotonic()-started)
            if left <= 0:
                timed_out = True
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
                break
            try:
                child.wait(timeout=min(30, left))
            except subprocess.TimeoutExpired:
                print(f"RUNNING {log.name}: {time.monotonic()-started:.1f}s", flush=True)
    return {"command": command, "cwd": str(root), "lean_path": env["LEAN_PATH"], "exit_code": child.returncode,
            "timed_out": timed_out, "seconds": round(time.monotonic()-started, 3), "timeout_seconds": timeout,
            "log_path": str(log), "log_sha256": sha(log)}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("prepare", "verify"))
    p.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    p.add_argument("--baseline-objects", type=Path, default=Path("/tmp/master-proof-final"))
    p.add_argument("--build", type=Path, default=Path("/tmp/rsa-frontier-build"))
    p.add_argument("--lean", default="/workspace/scratch/91b4d25a24a5/toolchains/lean-4.35.0-linux/bin/lean")
    p.add_argument("--timeout", type=int, default=600)
    p.add_argument("--resume-successful", type=Path,
                   help="Reuse successful changed-module compilations from a fully hash-matching prior receipt")
    a = p.parse_args()
    root, objects, build = a.root.resolve(), a.baseline_objects.resolve(), a.build.resolve()
    out = root / "audit/frontier"
    destination = out / ("prepare.json" if a.action == "prepare" else "verification.json")
    receipt = {"schema": "rsa-frontier-hash-reuse-v1", "public_byline": "Dom the Developer", "action": a.action,
               "success": False, "status": "started", "verifier_sha256": sha(__file__), "fresh_compilation": [],
               "resumed_compilation": [], "axiom_audit": "not_run"}
    save(destination, receipt)
    try:
        require(0 < a.timeout <= 600, "Timeout must be between 1 and 600 seconds")
        spec = importlib.util.spec_from_file_location("frontier_master_helpers", root / "check_master.py")
        helper = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(helper)
        receipt["source_inventory_helper_sha256"] = sha(root / "check_master.py")
        baseline, reuse = baseline_check(root, objects, helper)
        ordered = source_closure(root, baseline, helper, a.action == "verify")
        receipt.update(baseline=reuse, import_closure=ordered, toolchain_pin=baseline["toolchain_pin"])
        if a.action == "prepare":
            receipt.update(success=True, status="baseline_hash_validation_passed_no_compiler_invoked", compiler_invoked=False)
            save(destination, receipt)
            print(f"Validated {reuse['reused_count']} unchanged source/object pairs; no compiler invoked.")
            return 0
        compiler = subprocess.check_output([a.lean, "--version"], text=True, timeout=30).strip()
        require(compiler == baseline["compiler"], f"Exact compiler mismatch: {compiler}")
        receipt.update(compiler=compiler, compiler_path=str(Path(a.lean).resolve()), compiler_sha256=sha(a.lean), compiler_invoked=True)
        receipt["builder_modules"] = [builder_check(root, build, name, compiler) for name in NEW]
        for obj in build.rglob("*.olean"):
            require(".".join(obj.relative_to(build).with_suffix("").parts) in TARGETS, f"Unexpected import-shadowing object: {obj}")
        view, view_records = import_view(build, objects, baseline)
        paths = [str(view), *reuse["external_dependency_paths"]]
        env = os.environ.copy()
        env["LEAN_PATH"], env["LEAN_NUM_THREADS"] = os.pathsep.join(paths), "1"
        receipt.update(dependency_paths=paths, import_view=view_records)
        initial = {name: sha(modpath(root, name, ".lean")) for name in ordered}
        receipt["source_sha256"] = initial
        resumed = resume_successes(a.resume_successful.resolve(), receipt, root, build, objects, view) \
            if a.resume_successful else {}
        save(destination, receipt)
        for name in CHANGED:
            if name in resumed:
                receipt["resumed_compilation"].append(resumed[name])
                print(f"REUSE {name}: prior successful compilation and all recorded inputs hash-match; no recompile.", flush=True)
                save(destination, receipt)
                continue
            src, obj = modpath(root, name, ".lean"), modpath(build, name, ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            command = [a.lean, "-j1", "-DwarningAsError=true", "-o", str(obj), str(src.relative_to(root))]
            result = run(command, root, env, out / (name+".log"), a.timeout)
            result.update(module=name, source_sha256=initial[name], verification="fresh_compilation")
            receipt["fresh_compilation"].append(result)
            save(destination, receipt)
            require(result["exit_code"] == 0 and not result["timed_out"], f"Compilation failed: {name}")
            require(sha(src) == initial[name], f"Source changed during compilation: {name}")
            result["object_sha256"] = sha(obj)
            result["sidecar_sha256"] = {str(p): sha(p) for suffix in (".private", ".server")
                                         if (p := Path(str(obj) + suffix)).exists()}
            _, receipt["import_view"] = import_view(build, objects, baseline)
            save(destination, receipt)
        names = sorted({n for m in ordered for n in helper.public_theorems(modpath(root, m, ".lean").read_text())})
        receipt["public_theorems"] = names
        audit = out / "FrontierAxiomAudit.lean"
        audit.write_text("import Master\n\n"+"\n".join("#print axioms "+n for n in names)+"\n")
        receipt["audit_source_sha256"] = sha(audit)
        result = run([a.lean, "-j1", "-DwarningAsError=true", str(audit)], root, env, out / "axioms.log", a.timeout)
        receipt["audit_command"] = result
        require(result["exit_code"] == 0 and not result["timed_out"], "Axiom audit compilation failed")
        log = (out / "axioms.log").read_text()
        returned = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
        observed = {x.strip() for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log, re.S)
                    for x in block.split(",") if x.strip()}
        require(set(returned) == set(names) and len(returned) == len(names), "Incomplete/duplicate public theorem audit")
        require(observed <= ALLOWED, f"Unexpected axioms: {sorted(observed-ALLOWED)}")
        _, after = baseline_check(root, objects, helper)
        require(after == reuse, "Baseline changed during verification")
        require(sha(root / "check_master.py") == receipt["source_inventory_helper_sha256"], "Audit helper changed")
        require(all(sha(modpath(root, n, ".lean")) == h for n, h in initial.items()), "Source changed during audit")
        require([builder_check(root, build, n, compiler) for n in NEW] == receipt["builder_modules"], "Builder object/receipt changed")
        compiled = receipt["fresh_compilation"] + receipt["resumed_compilation"]
        require(all(sha(modpath(build, r["module"], ".olean")) == r["object_sha256"] for r in compiled),
                "Recompiled object changed during audit")
        require(all(Path(p).is_file() and sha(p) == h for r in compiled
                    for p, h in r["sidecar_sha256"].items()), "Recompiled sidecar changed during audit")
        require(import_view(build, objects, baseline)[1] == receipt["import_view"],
                "Import view changed during verification")
        require(all(sha(r["log_path"]) == r["log_sha256"] for r in compiled),
                "Compilation log changed during verification")
        receipt.update(success=True, status="verified_with_explicit_baseline_reuse", axiom_audit="passed",
                       observed_axioms=sorted(observed), returned_theorem_count=len(returned), exact_audit_name_coverage=True,
                       baseline_revalidated_after_audit=True,
                       fresh_modules=[r["module"] for r in receipt["fresh_compilation"]],
                       resumed_modules=[r["module"] for r in receipt["resumed_compilation"]],
                       reused_modules=reuse["reused_count"])
        save(destination, receipt)
        print(f"Verified {len(returned)} current public theorem roots; baseline reused, not rebuilt.", flush=True)
        return 0
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        receipt.update(success=False, status="failed", error=str(exc))
        save(destination, receipt)
        print(f"Frontier verification failed: {exc}", file=sys.stderr, flush=True)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
