#!/usr/bin/env python3
"""Verify the better.lean foundation extension with bounded baseline reuse.

By Dom the Developer.

`prepare` validates the pinned baseline, local sources, cached objects, compiler
binary and dependency pins without invoking Lean. `verify` uses a new empty
build directory, reuses unaffected baseline objects, freshly compiles the new
modules, changed sources and all their importers, and audits the complete current
Master theorem closure. External pinned package caches are reused, not rebuilt.

This receipt-based replay requires the recorded baseline object caches. For a
portable full rebuild from the pinned sources, run `lake exe cache get` followed
by `lake build Master` in the lean directory, using its lean-toolchain and
lake-manifest.json. Such a rebuild is a different validation scope.

Examples:
  python3 audit/better-foundations/verify.py prepare --lean /path/to/lean
  python3 audit/better-foundations/verify.py verify --lean /path/to/lean \
    --build /tmp/better-foundations-final

A verification build directory must not already exist. After an unsuccessful
attempt, use a different --build directory; earlier evidence is retained.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
BASE_COMMIT = "3bd6203fd81f3d0dac21d4d19289d139ad1090d7"
BASE_RECEIPT = "audit/contraction-boundary/verification.json"
CHANGED = {"better", "Master", "RSAMap.RealLTargets"}
CORE_NEW = {"Research." + name for name in (
    "UnboundedInputs", "ExactWorstCase", "RealRateHierarchy", "ZeroExponent")}
ALLOWED_NEW = CORE_NEW | {"Research.DiscreteToReal", "Research.RealToDiscrete"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL_ROOTS = {"Init", "Std", "Lean", "Lake", "Mathlib", "Aesop", "Batteries",
                  "Qq", "ProofWidgets", "Plausible", "LeanSearchClient", "ImportGraph", "Cli"}
FORBIDDEN = (r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b|"
             r"Lean\.(trustCompiler|ofReduceBool|ofReduce)\b|debug\.skipKernelTC")
DIAGNOSTIC = r"\b(?:warning|error)(?:\([^)]*\))?:"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def module_path(root, module, suffix=".lean"):
    return root / (module.replace(".", "/") + suffix)


def committed_bytes(root, relative):
    return subprocess.check_output(
        ["git", "show", BASE_COMMIT + ":lean/" + relative], cwd=root,
        stderr=subprocess.PIPE, timeout=30)


def load_helper(path):
    spec = importlib.util.spec_from_file_location("better_foundations_inventory", path)
    require(spec is not None and spec.loader is not None, "Cannot load source inventory helper")
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    return helper


def baseline_check(root, lean):
    receipt_path = root / BASE_RECEIPT
    require(receipt_path.read_bytes() == committed_bytes(root, BASE_RECEIPT),
            "Baseline receipt differs from the pinned commit")
    prior = json.loads(receipt_path.read_text())
    require(prior.get("success") is True and prior.get("axiom_audit") == "passed" and
            prior.get("exact_audit_name_coverage") is True, "Baseline lacks a complete successful audit")
    require(set(prior.get("observed_axioms", [])) <= ALLOWED_AXIOMS, "Unexpected baseline axioms")
    names = set(prior["import_closure"])
    require(len(names) == len(prior["import_closure"]) == 130 and
            names == set(prior["source_sha256"]) and CHANGED <= names,
            "Baseline source/module inventory mismatch")
    helper_path = root / "check_master.py"
    require(sha(helper_path) == prior["source_inventory_helper_sha256"] and
            helper_path.read_bytes() == committed_bytes(root, "check_master.py"),
            "Source inventory helper changed")
    helper = load_helper(helper_path)
    pin_hashes = {}
    for filename in ("lean-toolchain", "lake-manifest.json"):
        path = root / filename
        require(path.read_bytes() == committed_bytes(root, filename), f"Dependency pin changed: {filename}")
        pin_hashes[filename] = sha(path)
    require((root / "lean-toolchain").read_text().strip() ==
            prior["toolchain_pin"] == "leanprover/lean4:v4.35.0", "Toolchain pin mismatch")
    require(lean.is_file() and sha(lean) == prior["compiler_sha256"], "Compiler binary hash mismatch")
    ledger = {}
    for group in (prior["baseline"]["modules"], prior["builder_modules"], prior["fresh_compilation"]):
        for row in group:
            ledger[row["module"]] = {**ledger.get(row["module"], {}), **row}
    views = {row["module"]: row for row in prior["import_view"]}
    require(set(views) == set(ledger) == names and len(views) == len(prior["import_view"]),
            "Baseline object inventory mismatch")
    records, objects = [], {}
    for name in sorted(names):
        source = module_path(root, name)
        expected_source = prior["source_sha256"][name]
        require(sha_bytes(committed_bytes(root, name.replace(".", "/") + ".lean")) == expected_source,
                f"Baseline source was not the pinned source: {name}")
        require(source.is_file(), f"Missing current baseline source: {name}")
        if name not in CHANGED:
            require(sha(source) == expected_source, f"Unplanned source change: {name}")
        obj = Path(views[name]["object_path"])
        expected_object = views[name]["object_sha256"]
        require(obj.is_file() and sha(obj) == expected_object == ledger[name]["object_sha256"],
                f"Baseline object mismatch: {name}")
        sidecars = {}
        expected_sidecars = ledger[name].get("sidecar_sha256", {})
        for suffix in (".private", ".server"):
            sidecar = Path(str(obj) + suffix)
            expected = expected_sidecars.get(str(sidecar), expected_sidecars.get(sidecar.name))
            require(sidecar.exists() == (expected is not None), f"Sidecar presence mismatch: {name}{suffix}")
            if sidecar.exists():
                require(sha(sidecar) == expected, f"Baseline sidecar mismatch: {name}{suffix}")
                sidecars[str(sidecar)] = expected
        require(len(expected_sidecars) == len(sidecars), f"Unrecognized baseline sidecar: {name}")
        objects[name] = obj
        records.append(dict(module=name, baseline_source_sha256=expected_source,
            current_source_sha256=sha(source), object_path=str(obj), object_sha256=expected_object,
            sidecar_sha256=sidecars, verification="excluded_pending_fresh_compilation" if name in CHANGED
                else "hash_matched_baseline_reuse_not_fresh_compilation"))
    external = prior["baseline"]["external_dependency_paths"]
    require(prior["dependency_paths"][1:] == external and
            all(Path(path).is_dir() for path in external), "External package cache paths changed or missing")
    baseline = dict(commit=BASE_COMMIT, receipt_path=str(receipt_path), receipt_sha256=sha(receipt_path),
        modules=records, source_change_seeds=sorted(CHANGED),
        pin_file_sha256=pin_hashes, external_dependency_paths=external,
        external_cache_scope="Pinned package caches reused; no independent package rebuild or recertification.")
    return prior, baseline, objects, helper


def current_closure(root, baseline_names, helper):
    visiting, seen, ordered = set(), set(), []
    def visit(name):
        require(name not in visiting, f"Cyclic local import: {name}")
        if name in seen:
            return
        source = module_path(root, name)
        if not source.is_file():
            require(name.split(".")[0] in EXTERNAL_ROOTS, f"Missing local import: {name}")
            return
        require(name in baseline_names | ALLOWED_NEW, f"Unexpected new local module: {name}")
        clean = helper.without_comments(source.read_text())
        require(not re.search(FORBIDDEN, clean), f"Forbidden proof construct: {name}")
        visiting.add(name)
        for dependency in helper.imports(source.read_text()):
            visit(dependency)
        visiting.remove(name)
        seen.add(name)
        ordered.append(name)
    visit("Master")
    new = set(ordered) - baseline_names
    require(baseline_names <= set(ordered) and CORE_NEW <= new <= ALLOWED_NEW,
            "Current closure drops baseline modules or omits core new modules")
    fresh = new | CHANGED
    # Topological order propagates invalidation to every transitive importer.
    # Only CHANGED sources may differ from baseline; unchanged importers are
    # nevertheless rebuilt against the newly compiled dependencies.
    for name in ordered:
        if set(helper.imports(module_path(root, name).read_text())) & fresh:
            fresh.add(name)
    for name in baseline_names - fresh:
        require(not (set(helper.imports(module_path(root, name).read_text())) & fresh),
                f"Reused module imports a changed/new module: {name}")
    theorems = [theorem for name in ordered for theorem in
                helper.public_theorems(module_path(root, name).read_text())]
    require(len(theorems) == len(set(theorems)), "Duplicate names in theorem inventory")
    return ordered, fresh, sorted(theorems)


def apply_rebuild_plan(baseline, fresh):
    names = {row["module"] for row in baseline["modules"]}
    baseline["reused_count"] = len(names - fresh)
    baseline["excluded_modules"] = sorted(names & fresh)
    for row in baseline["modules"]:
        row["verification"] = ("excluded_pending_fresh_compilation" if row["module"] in fresh
            else "hash_matched_baseline_reuse_not_fresh_compilation")


def object_record(path):
    return dict(object_sha256=sha(path), sidecar_sha256={str(Path(str(path) + suffix)):
        sha(Path(str(path) + suffix)) for suffix in (".private", ".server")
        if Path(str(path) + suffix).exists()})


def run_command(command, root, env, log, timeout):
    started = time.monotonic()
    timed_out = False
    with log.open("w") as stream:
        try:
            result = subprocess.run(command, cwd=root, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=timeout)
            exit_code = result.returncode
        except subprocess.TimeoutExpired:
            timed_out, exit_code = True, None
    return dict(command=command, cwd=str(root), lean_path=env["LEAN_PATH"],
        exit_code=exit_code, timed_out=timed_out, seconds=round(time.monotonic() - started, 3),
        timeout_seconds=timeout, log_path=str(log), log_sha256=sha(log))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=("prepare", "verify"))
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--build", type=Path, default=Path("/tmp/better-foundations-final"))
    parser.add_argument("--lean", type=Path,
        default=Path("/workspace/scratch/03e0cabdd2f2/lean-runtime/lean-4.35.0-linux/bin/lean"))
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args()
    root, build, lean = args.root.resolve(), args.build.absolute(), args.lean.resolve()
    out = root / "audit/better-foundations"
    run_id = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime()) + "-" + str(time.time_ns() % 1000000000)
    attempt = out / ("preparations" if args.action == "prepare" else "attempts") / run_id
    attempt.mkdir(parents=True, exist_ok=False)
    destination = out / ("prepare.json" if args.action == "prepare" else "verification.json")
    receipt = dict(schema="better-foundations-v1", public_byline="Dom the Developer",
        action=args.action, success=False, status="started", verifier_sha256=sha(__file__),
        attempt_directory=str(attempt), compiler_invoked=False, fresh_compilation=[], axiom_audit="not_run")
    def checkpoint():
        save(attempt / "verification.json", receipt)
        save(destination, receipt)
    checkpoint()
    try:
        require(0 < args.timeout <= 600, "Timeout must be between 1 and 600 seconds")
        require(not build.resolve().is_relative_to(root), "Build objects must be outside the source tree")
        prior, baseline, baseline_objects, helper = baseline_check(root, lean)
        ordered, fresh, theorems = current_closure(root, set(prior["import_closure"]), helper)
        apply_rebuild_plan(baseline, fresh)
        reused_count = baseline["reused_count"]
        initial_sources = {name: sha(module_path(root, name)) for name in ordered}
        new_modules = set(ordered) - set(prior["import_closure"])
        receipt.update(baseline=baseline, import_closure=ordered, source_sha256=initial_sources,
            source_inventory_helper_sha256=sha(root / "check_master.py"),
            toolchain_pin=prior["toolchain_pin"], compiler_path=str(lean), compiler_sha256=sha(lean),
            module_count=len(ordered), reused_modules=reused_count, fresh_modules=[n for n in ordered if n in fresh],
            new_module_count=len(new_modules), public_theorems=theorems,
            new_public_theorems=sorted(set(theorems) - set(prior["public_theorems"])),
            source_scan=dict(status="passed", modules=len(ordered), forbidden_pattern=FORBIDDEN))
        receipt["new_theorem_count"] = len(receipt["new_public_theorems"])
        if args.action == "prepare":
            receipt.update(success=True, status="baseline_and_sources_validated_no_compiler_invoked")
            checkpoint()
            print(json.dumps(dict(status=receipt["status"], reused_modules=reused_count,
                fresh_modules=receipt["fresh_modules"], public_theorems=len(theorems))))
            return 0
        require(not build.exists() and not build.is_symlink(), "Build directory already exists; choose a fresh --build path")
        compiler = subprocess.check_output([str(lean), "--version"], text=True, timeout=30).strip()
        require(compiler == prior["compiler"], "Compiler version differs from the pinned baseline")
        receipt.update(compiler=compiler, compiler_invoked=True, build_directory=str(build))
        build.mkdir(parents=True, exist_ok=False)
        objects = {}
        for name in sorted(set(prior["import_closure"]) - fresh):
            target = module_path(build, name, ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            original = baseline_objects[name]
            for suffix in ("", ".private", ".server"):
                src = Path(str(original) + suffix)
                if src.exists():
                    Path(str(target) + suffix).symlink_to(src.resolve())
            objects[name] = target
        paths = [str(build), *baseline["external_dependency_paths"]]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")
        receipt["dependency_paths"] = paths
        for name in ordered:
            if name not in fresh:
                continue
            source, obj = module_path(root, name), module_path(build, name, ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            require(not obj.exists() and not obj.is_symlink(), f"Fresh object already exists: {name}")
            dependencies = {dep: sha(objects[dep]) for dep in helper.imports(source.read_text()) if dep in objects}
            command = [str(lean), "-j1", "-DwarningAsError=true", "-o", str(obj), str(source)]
            row = run_command(command, root, env, attempt / (name + ".log"), args.timeout)
            row.update(module=name, source_sha256=initial_sources[name], object_path=str(obj),
                       local_dependency_objects=dependencies, verification="fresh_compilation")
            receipt["fresh_compilation"].append(row)
            checkpoint()
            require(row["exit_code"] == 0 and not re.search(DIAGNOSTIC, Path(row["log_path"]).read_text()),
                    f"Compilation failed or produced diagnostics: {name}; see {row['log_path']}")
            require(sha(source) == initial_sources[name], f"Source changed while compiling: {name}")
            row.update(object_record(obj))
            objects[name] = obj
            checkpoint()
            print(f"Compiled {name}", flush=True)
        audit = attempt / "MasterAxiomAudit.lean"
        audit.write_text("import Master\n\n" + "\n".join("#print axioms " + n for n in theorems) + "\n")
        command = [str(lean), "-j1", "-DwarningAsError=true", str(audit)]
        audit_result = run_command(command, root, env, attempt / "axioms.log", args.timeout)
        log = Path(audit_result["log_path"]).read_text()
        returned = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
        observed = {item.strip() for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log, re.S)
                    for item in block.split(",") if item.strip()}
        coverage = len(returned) == len(theorems) and set(returned) == set(theorems)
        receipt.update(audit_execution=audit_result, audit_source_sha256=sha(audit),
            returned_theorem_count=len(returned), exact_audit_name_coverage=coverage,
            observed_axioms=sorted(observed))
        require(audit_result["exit_code"] == 0 and not re.search(DIAGNOSTIC, log) and coverage and
                observed <= ALLOWED_AXIOMS, "Axiom audit failed; see its captured log")
        receipt["axiom_audit"] = "passed"
        require({n: sha(module_path(root, n)) for n in ordered} == initial_sources,
                "Source changed after compilation or during audit")
        _, final_baseline, _, _ = baseline_check(root, lean)
        apply_rebuild_plan(final_baseline, fresh)
        require(final_baseline == baseline, "Baseline evidence changed during verification")
        for row in receipt["fresh_compilation"]:
            current = object_record(Path(row["object_path"]))
            require(all(current[key] == row[key] for key in current),
                    f"Fresh object changed after compilation: {row['module']}")
        receipt.update(import_view=[dict(module=n, import_path=str(objects[n]),
            object_path=str(objects[n].resolve()), **object_record(objects[n])) for n in ordered],
            baseline_revalidated_after_audit=True, status="verified_with_explicit_baseline_reuse", success=True)
        checkpoint()
        print(json.dumps(dict(status=receipt["status"], success=True, reused_modules=reused_count,
            freshly_compiled_modules=len(fresh), audited_theorems=len(returned),
            new_theorems=receipt["new_theorem_count"])), flush=True)
        return 0
    except Exception as error:
        receipt.update(status="failed", success=False, error=str(error))
        checkpoint()
        print(str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
