#!/usr/bin/env python3
"""Verify the contraction extension with explicit baseline reuse.

By Dom the Developer. `prepare` invokes no compiler. `verify` validates five
original builder receipts, freshly compiles Master, and freshly audits every
inventoried public theorem. The 124 unchanged local objects and pinned external
package caches are reused, not rebuilt. Every attempt retains its own evidence.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

BASE_COMMIT = "448cd8185e22eef878641ce9fd4266c408e3867f"
NEW = tuple("Research." + name for name in (
    "ContractionConstruction", "ContractionBudget", "ContractionSlack",
    "ContractionThreshold", "ContractionBoundary"))
CHANGED = {"Master"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = {"Init", "Std", "Lean", "Lake", "Mathlib", "Aesop", "Batteries", "Qq",
            "ProofWidgets", "Plausible", "LeanSearchClient", "ImportGraph", "Cli"}
FORBIDDEN = (r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b|"
             r"Lean\.(trustCompiler|ofReduceBool|ofReduce)\b|debug\.skipKernelTC")
DIAGNOSTIC = r"\b(?:warning|error)(?:\([^)]*\))?:"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n")
    temporary.replace(path)


def load_helper(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, f"Cannot load helper: {path}")
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def modpath(root, name, suffix=".olean"):
    return root / (name.replace(".", "/") + suffix)


def committed_bytes(root, relative):
    return subprocess.check_output(
        ["git", "show", BASE_COMMIT + ":" + relative], cwd=root.parent,
        stderr=subprocess.PIPE, timeout=30)


def baseline_check(root, helper):
    """Overlay the final prior results onto their superseded baseline rows."""
    path = root / "audit/frontier/verification.json"
    require(path.read_bytes() == committed_bytes(root, "lean/audit/frontier/verification.json"),
            "Published frontier receipt changed")
    prior = json.loads(path.read_text())
    require(prior.get("success") is True and prior.get("axiom_audit") == "passed" and
            prior.get("exact_audit_name_coverage") is True, "Unverified frontier baseline")
    require(prior.get("returned_theorem_count") == 2050 and len(prior["import_closure"]) == 125,
            "Unexpected frontier baseline size")
    require(set(prior["observed_axioms"]) <= ALLOWED, "Unexpected frontier axioms")
    require(sha(root / "check_master.py") == prior["source_inventory_helper_sha256"],
            "Source inventory helper changed")
    require(sha(root / "audit/frontier/verify_frontier.py") == prior["verifier_sha256"],
            "Frontier verifier helper changed")
    pins = {}
    for filename in ("lean-toolchain", "lake-manifest.json"):
        require((root / filename).read_bytes() == committed_bytes(root, "lean/" + filename),
                f"Changed dependency pin: {filename}")
        pins[filename] = sha(root / filename)
    require((root / "lean-toolchain").read_text().strip() ==
            prior["toolchain_pin"] == "leanprover/lean4:v4.35.0", "Toolchain mismatch")
    ledger = {}
    for group in (prior["baseline"]["modules"], prior["builder_modules"],
                  prior.get("resumed_compilation", []), prior["fresh_compilation"]):
        for row in group:
            ledger[row["module"]] = {**ledger.get(row["module"], {}), **row}
    require(set(ledger) == set(prior["import_closure"]) == set(prior["source_sha256"]),
            "Overlaid baseline does not match the complete prior closure")
    views = {row["module"]: row for row in prior["import_view"]
             if row["import_path"].endswith(".olean")}
    require(set(views) == set(ledger), "Incomplete frontier object view")
    records, objects = [], {}
    for name in sorted(ledger):
        row = ledger[name]
        source = modpath(root, name, ".lean")
        obj = Path(views[name]["object_path"])
        require(source.is_file() and obj.is_file(), f"Missing baseline source/object: {name}")
        require(sha(obj) == row["object_sha256"], f"Baseline object changed: {name}")
        expected_source = prior["source_sha256"][name]
        require(row.get("source_sha256", expected_source) == expected_source,
                f"Inconsistent overlaid baseline source: {name}")
        if name not in CHANGED:
            require(sha(source) == expected_source, f"Unplanned source change: {name}")
            require(not (set(helper.imports(source.read_text())) & (CHANGED | set(NEW))),
                    f"Reused module depends on a changed/new module: {name}")
        require(not re.search(FORBIDDEN, helper.without_comments(source.read_text())),
                f"Forbidden construct: {name}")
        sidecars = {}
        for suffix in (".private", ".server"):
            sidecar = Path(str(obj) + suffix)
            if sidecar.exists():
                expected = row.get("sidecar_sha256", {}).get(
                    str(sidecar), row.get("sidecar_sha256", {}).get(sidecar.name))
                require(expected == sha(sidecar), f"Unbound baseline sidecar: {sidecar}")
                sidecars[str(sidecar)] = expected
        objects[name] = obj
        records.append(dict(module=name, source_sha256=sha(source),
            baseline_source_sha256=expected_source, object_path=str(obj),
            object_sha256=sha(obj), sidecar_sha256=sidecars,
            verification="excluded_from_reuse_pending_rebuild" if name in CHANGED else
                         "hash_matched_frontier_reuse_not_fresh_compilation"))
    external = prior["baseline"]["external_dependency_paths"]
    require(prior["dependency_paths"][1:] == external, "Unexpected package path ordering")
    require(all(Path(p).is_dir() for p in external), "Missing external package cache")
    reuse = dict(receipt_path=str(path), receipt_sha256=sha(path), commit=BASE_COMMIT,
        modules=records, reused_count=124, excluded_modules=["Master"],
        overlay_order=["baseline.modules", "builder_modules", "resumed_compilation", "fresh_compilation"],
        pin_file_sha256=pins, external_dependency_paths=external,
        external_cache_scope="Pinned package caches reused; no independent package rebuild or recertification.")
    return prior, reuse, objects


def source_closure(root, prior, helper, complete):
    permitted = set(prior["import_closure"]) | set(NEW)
    seen, visiting, ordered = set(), set(), []
    def visit(name):
        require(name not in visiting, f"Cyclic local import: {name}")
        if name in seen:
            return
        source = modpath(root, name, ".lean")
        if not source.exists():
            if name in NEW and not complete:
                return
            require(name.split(".")[0] in EXTERNAL, f"Missing local import: {name}")
            return
        require(name in permitted, f"Unplanned local import: {name}")
        require(not re.search(FORBIDDEN, helper.without_comments(source.read_text())),
                f"Forbidden construct: {name}")
        visiting.add(name)
        for dependency in helper.imports(source.read_text()):
            visit(dependency)
        visiting.remove(name)
        seen.add(name)
        ordered.append(name)
    visit("Master")
    if complete:
        require(set(ordered) == permitted and len(ordered) == 130,
                "Master closure must contain all 125 baseline and five new modules")
    return ordered


def make_view(view, build, old_objects, allow_missing):
    """Expose one complete local-object tree instead of partial namespaces."""
    objects = {**old_objects, **{name: modpath(build, name) for name in NEW},
               "Master": modpath(build, "Master")}
    records, expected = [], set()
    for name, obj in sorted(objects.items()):
        require(allow_missing or obj.is_file(), f"Missing final object: {name}")
        for suffix in ("", ".private", ".server"):
            source = Path(str(obj) + suffix)
            if suffix and not source.exists():
                continue
            link = Path(str(modpath(view, name)) + suffix)
            expected.add(link)
            link.parent.mkdir(parents=True, exist_ok=True)
            if link.exists() or link.is_symlink():
                require(link.is_symlink() and link.resolve() == source.resolve(),
                        f"Unexpected import-view entry: {link}")
            else:
                link.symlink_to(source)
            records.append(dict(module=name, import_path=str(link), object_path=str(source),
                object_sha256=sha(source) if source.is_file() else None,
                classification="new_or_changed_object" if name in set(NEW) | CHANGED else
                               "hash_matched_frontier_object"))
    require(all(p.is_dir() or p in expected for p in view.rglob("*")),
            "Unexpected entry in namespace-safe import view")
    return objects, records


def resolve_object(module, paths, compiler):
    """Match namespace-root selection, including the compiler's standard library."""
    roots = [Path(p) for p in paths.split(os.pathsep) if p]
    roots.append(Path(compiler).resolve().parent.parent / "lib/lean")
    top = module.split(".")[0]
    for directory in roots:
        if (directory / top).is_dir() or (directory / (top + ".olean")).is_file():
            candidate = modpath(directory, module)
            require(candidate.is_file(), f"Namespace shadowing: {module} under {directory}")
            return candidate
    raise ValueError(f"Cannot resolve recorded builder import: {module}")


def builder_checks(root, build, prior, old_objects, helper, frontier, complete):
    names = [name for name in NEW if (build / "receipts" / (name + ".json")).exists()]
    require(not complete or set(names) == set(NEW), "Not all five builder receipts are ready")
    rows = [frontier.builder_check(root, build, name, prior["compiler"]) for name in names]
    objects = {**old_objects, **{row["module"]: modpath(build, row["module"]) for row in rows}}
    expected = {name: sha(obj) for name, obj in objects.items()}
    for row in rows:
        name, command = row["module"], row["command"]
        require(len(command) == 6 and command.count("-j1") == 1 and
                command.count("-DwarningAsError=true") == 1 and command.count("-o") == 1,
                f"Unexpected or insufficient builder flags: {name}")
        require(sha(command[0]) == prior["compiler_sha256"], f"Builder executable changed: {name}")
        if "compiler_sha256" in row:
            require(row["compiler_sha256"] == prior["compiler_sha256"], f"Builder binary hash mismatch: {name}")
        require(Path(row["cwd"]).resolve() == root, f"Builder working directory mismatch: {name}")
        require(isinstance(row.get("lean_path"), str) and row["lean_path"], f"Missing builder LEAN_PATH: {name}")
        log = Path(row["log_path"])
        require(not re.search(DIAGNOSTIC, log.read_text()), f"Builder diagnostics: {name}")
        original = json.loads((build / "receipts" / (name + ".json")).read_text())
        if "log_sha256" in original:
            require(original["log_sha256"] == sha(log), f"Builder log hash mismatch: {name}")
        dependencies, external = {}, {}
        for dep in helper.imports(modpath(root, name, ".lean").read_text()):
            resolved = resolve_object(dep, row["lean_path"], command[0])
            if dep in objects:
                require(sha(resolved) == expected[dep], f"Builder dependency mismatch: {name}->{dep}")
                dependencies[dep] = dict(source_sha256=sha(modpath(root, dep, ".lean")),
                                        object_path=str(resolved), object_sha256=expected[dep])
            else:
                require(dep.split(".")[0] in EXTERNAL, f"Unrecognized builder dependency: {name}->{dep}")
                allowed_roots = [Path(p).resolve() for p in prior["baseline"]["external_dependency_paths"]]
                allowed_roots.append(Path(command[0]).resolve().parent.parent / "lib/lean")
                require(any(resolved.resolve().is_relative_to(p) for p in allowed_roots),
                        f"External dependency shadowed by a local directory: {name}->{dep}")
                external[dep] = str(resolved)
        for dep, binding in original.get("local_dependencies", {}).items():
            require(dep in dependencies and binding["source_sha256"] == dependencies[dep]["source_sha256"] and
                    binding["object_sha256"] == dependencies[dep]["object_sha256"],
                    f"Recorded builder dependency changed: {name}->{dep}")
        if "base_dependency" in original:
            binding = original["base_dependency"]
            dep = binding["module"]
            require(dep in dependencies and binding["source_sha256"] == dependencies[dep]["source_sha256"] and
                    binding["object_sha256"] == dependencies[dep]["object_sha256"],
                    f"Recorded base dependency changed: {name}->{dep}")
        row.update(resolved_local_dependencies=dependencies, external_import_paths=external,
                   dependency_validation_scope="Integration-time resolution of recorded LEAN_PATH; original dependency fields also checked where present.")
    return rows


def copy_builders(build, rows, destination):
    records = []
    for row in rows:
        for kind, original, suffix in (
            ("receipt", build / "receipts" / (row["module"] + ".json"), ".json"),
            ("log", Path(row["log_path"]), ".log")):
            copied = destination / (row["module"] + suffix)
            copied.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, copied)
            require(copied.read_bytes() == original.read_bytes(), f"Builder evidence copy differs: {original}")
            records.append(dict(module=row["module"], kind=kind, original_path=str(original),
                original_sha256=sha(original), copy_path=str(copied), copy_sha256=sha(copied), byte_identical=True))
    save(destination / "copies.json", dict(public_byline="Dom the Developer", copies=records))
    return dict(manifest_path=str(destination / "copies.json"),
                manifest_sha256=sha(destination / "copies.json"), copies=records)


def examples_check(root, prior, objects, helper):
    path = root / "audit/contraction-boundary/examples-verification.json"
    if not path.exists():
        return {"status": "not_available", "freshly_compiled_by_integrator": False}
    row = json.loads(path.read_text())
    source = root / "audit/contraction-boundary/ConstructionExamples.lean"
    require(row.get("success") is True and row.get("exit_code") == 0 and
            row.get("status") == "verified_closed_examples", "Unsuccessful example receipt")
    require(row["compiler"] == prior["compiler"] and row["compiler_sha256"] == prior["compiler_sha256"] and
            sha(row["command"][0]) == prior["compiler_sha256"], "Example compiler mismatch")
    require(row["source_sha256"] == sha(source), "Example source changed")
    require(Path(row["cwd"]).resolve() == root and (root / row["command"][-1]).resolve() == source.resolve(),
            "Example command does not name its source")
    require(len(row["command"]) == 4 and "-j1" in row["command"] and
            "-DwarningAsError=true" in row["command"], "Unexpected example command flags")
    clean = helper.without_comments(source.read_text())
    require(not re.search(FORBIDDEN, clean), "Forbidden proof shortcut in examples")
    require(row["example_count"] == len(re.findall(r"^\s*example\b", clean, re.M)) == 12,
            "Example inventory differs from the original successful receipt")
    log = Path(row["log_path"])
    require(sha(log) == row["log_sha256"] and not re.search(DIAGNOSTIC, log.read_text()), "Example log changed")
    direct = set(helper.imports(source.read_text())) & set(objects)
    require(direct <= set(row["dependencies"]), "Example receipt omits a local import")
    for dep, expected in row["dependencies"].items():
        require(dep in objects and sha(objects[dep]) == expected and
                sha(resolve_object(dep, row["lean_path"], row["command"][0])) == expected,
                f"Example dependency changed: {dep}")
    return {**row, "receipt_path": str(path), "receipt_sha256": sha(path),
            "source_path": str(source), "freshly_compiled_by_integrator": False,
            "verification": "original_successful_closed_examples_hash_revalidated"}


def theorem_inventory(root, ordered, helper):
    names = [name for module in ordered
             for name in helper.public_theorems(modpath(root, module, ".lean").read_text())]
    require(len(names) == len(set(names)), "Duplicate names in current theorem inventory")
    return sorted(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "verify"))
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--build", type=Path, default=Path("/tmp/rsa-contraction-boundary-build"))
    parser.add_argument("--view", type=Path, default=Path("/tmp/rsa-contraction-boundary-imports"))
    parser.add_argument("--lean", default="/workspace/scratch/03e0cabdd2f2/lean-runtime/lean-4.35.0-linux/bin/lean")
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args()
    root, build, view = args.root.resolve(), args.build.resolve(), args.view.absolute()
    out = root / "audit/contraction-boundary"
    run_id = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime()) + "-" + str(time.time_ns() % 1000000000)
    attempt = out / ("preparations" if args.action == "prepare" else "attempts") / run_id
    attempt.mkdir(parents=True, exist_ok=False)
    destination = out / ("prepare.json" if args.action == "prepare" else "verification.json")
    receipt = dict(schema="rsa-contraction-boundary-v1", public_byline="Dom the Developer",
        action=args.action, success=False, status="started", verifier_sha256=sha(__file__),
        attempt_directory=str(attempt), fresh_compilation=[], axiom_audit="not_run", compiler_invoked=False)
    def checkpoint():
        save(attempt / "verification.json", receipt)
        save(destination, receipt)
    checkpoint()
    try:
        require(0 < args.timeout <= 600, "Timeout must be between 1 and 600 seconds")
        helper = load_helper("boundary_inventory_helper", root / "check_master.py")
        prior, reuse, old_objects = baseline_check(root, helper)
        frontier = load_helper("boundary_command_helper", root / "audit/frontier/verify_frontier.py")
        ordered = source_closure(root, prior, helper, args.action == "verify")
        rows = builder_checks(root, build, prior, old_objects, helper, frontier, args.action == "verify")
        objects, view_records = make_view(view, build, old_objects, allow_missing=True)
        receipt.update(baseline=reuse, import_closure=ordered, builder_modules=rows,
            import_view=view_records, toolchain_pin=prior["toolchain_pin"],
            source_inventory_helper_sha256=sha(root / "check_master.py"),
            command_helper_sha256=sha(root / "audit/frontier/verify_frontier.py"),
            expected_module_count=130, reused_modules=124)
        if args.action == "prepare":
            receipt.update(success=True, status="baseline_validated_no_compiler_invoked",
                pending_builders=[n for n in NEW if n not in {r["module"] for r in rows}])
            checkpoint()
            print(f"Prepared: 124 unchanged objects validated; {len(rows)}/5 builders ready; no compiler invoked.")
            return 0
        compiler = subprocess.check_output([args.lean, "--version"], text=True, timeout=30).strip()
        require(compiler == prior["compiler"] and sha(args.lean) == prior["compiler_sha256"], "Exact compiler mismatch")
        receipt.update(compiler=compiler, compiler_path=str(Path(args.lean).resolve()),
                       compiler_sha256=sha(args.lean), compiler_invoked=True)
        initial = {name: sha(modpath(root, name, ".lean")) for name in ordered}
        receipt["source_sha256"] = initial
        receipt["examples"] = examples_check(root, prior, objects, helper)
        receipt["builder_evidence"] = copy_builders(build, rows, attempt / "builders")
        paths = [str(view), *reuse["external_dependency_paths"]]
        env = os.environ.copy()
        env["LEAN_PATH"], env["LEAN_NUM_THREADS"] = os.pathsep.join(paths), "1"
        receipt["dependency_paths"] = paths
        for obj in build.rglob("*.olean"):
            require(".".join(obj.relative_to(build).with_suffix("").parts) in set(NEW) | CHANGED,
                    f"Unexpected local build object: {obj}")
        master = modpath(build, "Master")
        master.parent.mkdir(parents=True, exist_ok=True)
        for suffix in ("", ".private", ".server"):
            previous = Path(str(master) + suffix)
            if previous.exists():
                backup = attempt / "superseded-objects" / previous.name
                backup.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(previous, backup)
        checkpoint()
        command = [args.lean, "-j1", "-DwarningAsError=true", "-o", str(master), "Master.lean"]
        result = frontier.run(command, root, env, attempt / "Master.log", args.timeout)
        result.update(module="Master", source_sha256=initial["Master"], verification="fresh_compilation")
        receipt["fresh_compilation"].append(result)
        checkpoint()
        require(result["exit_code"] == 0 and not result["timed_out"], "Master compilation failed")
        require(not re.search(DIAGNOSTIC, Path(result["log_path"]).read_text()), "Master emitted diagnostics")
        result.update(object_sha256=sha(master), sidecar_sha256={str(p): sha(p) for suffix in
            (".private", ".server") if (p := Path(str(master) + suffix)).exists()})
        _, receipt["import_view"] = make_view(view, build, old_objects, allow_missing=False)
        names = theorem_inventory(root, ordered, helper)
        require(set(prior["public_theorems"]) <= set(names), "Previously audited theorem roots disappeared")
        require(len(names) == 2096 and len(set(names) - set(prior["public_theorems"])) == 46,
                "Expected exactly 2,096 public roots including 46 new roots")
        receipt["public_theorems"] = names
        receipt["new_public_theorems"] = sorted(set(names) - set(prior["public_theorems"]))
        audit = attempt / "BoundaryAxiomAudit.lean"
        audit.write_text("import Master\n\n" + "\n".join("#print axioms " + n for n in names) + "\n")
        receipt["audit_source_sha256"] = sha(audit)
        checkpoint()
        checked = frontier.run([args.lean, "-j1", "-DwarningAsError=true", str(audit)],
                               root, env, attempt / "axioms.log", args.timeout)
        receipt["audit_command"] = checked
        require(checked["exit_code"] == 0 and not checked["timed_out"], "Complete axiom audit failed")
        log = Path(checked["log_path"]).read_text()
        returned = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
        observed = {x.strip() for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log, re.S)
                    for x in block.split(",") if x.strip()}
        require(set(returned) == set(names) and len(returned) == len(names), "Incomplete or duplicate theorem audit")
        require(observed <= ALLOWED and not re.search(DIAGNOSTIC, log), "Unexpected axioms or audit diagnostics")
        _, after, _ = baseline_check(root, helper)
        require(after == reuse, "Baseline changed during verification")
        require(sha(__file__) == receipt["verifier_sha256"], "Verifier changed during the run")
        require(all(sha(modpath(root, n, ".lean")) == h for n, h in initial.items()), "Source changed during audit")
        require(source_closure(root, prior, helper, True) == ordered, "Import closure changed during audit")
        require(builder_checks(root, build, prior, old_objects, helper, frontier, True) == rows,
                "Builder receipt, source, object, log, or dependency changed during audit")
        require(examples_check(root, prior, objects, helper) == receipt["examples"], "Example evidence changed")
        require(make_view(view, build, old_objects, False)[1] == receipt["import_view"], "Import view changed")
        require(sha(master) == result["object_sha256"] and sha(result["log_path"]) == result["log_sha256"],
                "Master object or log changed during audit")
        require(all(sha(p) == h for p, h in result["sidecar_sha256"].items()), "Master sidecar changed")
        for copied in receipt["builder_evidence"]["copies"]:
            require(sha(copied["original_path"]) == copied["original_sha256"] ==
                    sha(copied["copy_path"]) == copied["copy_sha256"], "Builder evidence copy changed")
        receipt["published_builder_evidence"] = copy_builders(build, rows, out / "builders")
        receipt.update(success=True, status="verified_with_explicit_frontier_reuse", axiom_audit="passed",
            observed_axioms=sorted(observed), returned_theorem_count=len(returned),
            exact_audit_name_coverage=True, baseline_revalidated_after_audit=True,
            module_count=len(ordered), new_module_count=5, new_theorem_count=len(receipt["new_public_theorems"]),
            fresh_modules=["Master"], source_scan="no_forbidden_construct_in_checked_local_closure")
        checkpoint()
        print(f"Verified {len(ordered)} modules / {len(names)} theorem roots; 124 baseline objects reused, not rebuilt.", flush=True)
        return 0
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        receipt.update(success=False, status="failed", error=str(exc))
        checkpoint()
        print(f"Boundary verification failed: {exc}", file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
