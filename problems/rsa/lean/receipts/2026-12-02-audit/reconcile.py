#!/usr/bin/env python3
"""Reconcile fresh Lean evidence against the fixed inventory. By Dom the Developer.

Runs no compiler. Requires terminal live receipts, validates successful source
and log fingerprints, and retains unsuccessful attempts. Outputs are
directory-coverage.json and deterministic directory-replay-evidence.tar.gz.
Raw receipts retain provenance; coverage references use archive#member paths.
Runtime and dependency binaries are never packaged.
"""
from pathlib import Path, PurePosixPath
import argparse
import collections
import gzip
import hashlib
import io
import json
import os
import re
import tarfile

LEAN_ROOT = PurePosixPath("problems/rsa/lean")
REPORT_ROOT = LEAN_ROOT / "receipts/2026-12-02-audit"
ARCHIVE = "directory-replay-evidence.tar.gz"
BASELINE_COMMIT = "5a551c3e328ff432b8ea5e566426f34a97748a98"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NONTERMINAL = {"running", "pending", "preparing", "paused_for_memory_headroom"}


class EvidenceError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise EvidenceError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    return sha(Path(path).read_bytes())


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()


def compiler_profile(banner, declared=None):
    match = re.search(r"\bLean \(version ([^,\s)]+)", banner or "")
    require(match is not None, "Missing actual compiler version banner")
    actual = "v" + match.group(1)
    require(declared is None or actual == declared, f"Compiler/profile mismatch: {actual} != {declared}")
    return actual


def repo_source(source):
    """Relocate recorded absolute paths without resolving source symlinks."""
    text = str(source).replace("\\", "/")
    if text.startswith("/"):
        require("/problems/" in text, f"Cannot relocate repository source: {text}")
        text = "problems/" + text.split("/problems/", 1)[1]
    elif not text.startswith("problems/"):
        text = str(LEAN_ROOT / text)
    path = PurePosixPath(text)
    require(not path.is_absolute() and ".." not in path.parts, "Unsafe repository source path")
    return str(path)


def relocated_path(root, recorded, marker):
    root, path = Path(root), Path(recorded)
    if path.is_absolute():
        try:
            relative = path.relative_to(root)
        except ValueError:
            token = "/" + marker.strip("/") + "/"
            require(token in path.as_posix(), f"Cannot relocate evidence path: {recorded}")
            relative = Path(path.as_posix().split(token, 1)[1])
    else:
        relative = path
    require(".." not in relative.parts, "Evidence path leaves its supplied root")
    return root / relative


class Bundle:
    def __init__(self):
        self.members = {}

    def add(self, path, member, expected=None):
        path, member = Path(path), str(PurePosixPath(member))
        require(not member.startswith("/") and ".." not in PurePosixPath(member).parts, "Unsafe archive member")
        require(path.is_file(), f"Missing evidence file: {path}")
        data = path.read_bytes()
        require(expected is None or sha(data) == expected, f"Evidence SHA-256 mismatch: {path}")
        require(member not in self.members or self.members[member] == data, f"Conflicting archive member: {member}")
        self.members[member] = data
        return ARCHIVE + "#" + member

    def load(self, path, member, expected=None):
        ref = self.add(path, member, expected)
        return json.loads(self.members[member]), ref

    def tree(self, root, prefix, suffixes):
        root = Path(root)
        if root.is_dir():
            for path in sorted(root.rglob("*")):
                if path.is_file() and not path.is_symlink() and path.suffix in suffixes:
                    self.add(path, str(PurePosixPath(prefix) / path.relative_to(root).as_posix()))

    def write(self, path):
        manifest = [{"member": name, "sha256": sha(data), "bytes": len(data)}
                    for name, data in sorted(self.members.items())]
        members = dict(self.members)
        members["MANIFEST.json"] = json_bytes({"files": manifest})
        temporary = path.with_name(path.name + ".pending")
        with temporary.open("wb") as raw:
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=9) as zipped:
                with tarfile.open(fileobj=zipped, mode="w", format=tarfile.GNU_FORMAT) as archive:
                    for name, data in sorted(members.items()):
                        info = tarfile.TarInfo(name)
                        info.size, info.mode = len(data), 0o644
                        info.uid = info.gid = info.mtime = 0
                        info.uname = info.gname = ""
                        archive.addfile(info, io.BytesIO(data))
        return temporary, {"path": ARCHIVE, "sha256": file_sha(temporary), "members": len(members),
                           "uncompressed_bytes": sum(map(len, members.values())), "manifest": ARCHIVE + "#MANIFEST.json"}


class Reconciler:
    def __init__(self, args):
        self.args, self.repo, self.bundle = args, args.repo.resolve(), Bundle()
        self.output = self.repo / REPORT_ROOT
        self.inventory, self.inventory_ref = self.bundle.load(
            self.output / "baseline-source-inventory.json", "baseline/baseline-source-inventory.json")
        require(self.inventory["baseline_commit"] == BASELINE_COMMIT, "Fixed baseline commit changed")
        self.records, self.nonbaseline, self.summaries = {}, [], {}
        for source in self.inventory["files"]:
            item = dict(source, attempts=[], compatibility_attempts=[])
            path = self.repo / source["path"]
            if source["mode"] == "120000":
                target = os.readlink(path) if path.is_symlink() else None
                item["current_link_target"] = target
                item["current_link_sha256"] = sha(target.encode()) if target is not None else None
                expected = source["resolved_baseline_sha256"]
                item["symlink_matches_baseline"] = (target == source["symlink_target"] and
                    item["current_link_sha256"] == source["baseline_sha256"] and
                    path.resolve() == (self.repo / source["resolved_baseline_path"]).resolve())
            else:
                require(source["mode"] in {"100644", "100755"}, "Unexpected baseline source mode")
                expected = source["baseline_sha256"]
            item["expected_compiled_source_sha256"] = expected
            item["current_source_sha256"] = file_sha(path) if path.is_file() else None
            require(source["path"] not in self.records, "Duplicate baseline path")
            self.records[source["path"]] = item
        regular = sum(x["mode"] != "120000" for x in self.records.values())
        links = len(self.records) - regular
        require((regular, links) == (self.inventory["regular_source_files"], self.inventory["symlinks"]) == (444, 1),
                "Baseline denominator changed: expected 444 regular files and one symlink")
        require(dict(collections.Counter(x["expected_profile"] for x in self.records.values()
                                         if x["mode"] != "120000")) == self.inventory["profile_counts_regular"],
                "Baseline profile totals do not reconcile")

    def attempt(self, source, profile, result, receipt, log=None, log_member=None,
                log_sha256=None, log_hash_captured_now=False, **context):
        source = repo_source(source)
        status, source_hash = result["status"], result.get("source_sha256")
        entry = {"status": status, "profile": profile, "source_sha256": source_hash,
                 "receipt": receipt, **context}
        for key in ("module", "exit_code", "seconds", "warnings", "warning_count", "started_at_utc",
                    "started_utc", "elapsed_seconds", "timeout_seconds", "memory_limit_mb", "blocking_imports",
                    "blocked_by", "source_unchanged"):
            if key in result:
                entry[key] = result[key]
        if log is not None and Path(log).is_file():
            require(log_sha256 is not None or status != "passed" or log_hash_captured_now,
                    f"Successful source has no recorded log hash: {source}")
            entry["log"] = self.bundle.add(log, log_member, log_sha256)
            entry["log_sha256"] = file_sha(log)
            entry["log_hash_validation"] = "matches_receipt" if log_sha256 is not None else "captured_at_reconciliation"
        else:
            require(status != "passed", f"Successful source has no durable log: {source}")
            if log is not None:
                entry["log_unavailable"] = True
        if status == "passed":
            require(result.get("exit_code", 0) == 0, f"Successful source has a nonzero exit code: {source}")
            actual_path = self.repo / source
            matches = actual_path.is_file() and file_sha(actual_path) == source_hash
            entry["current_source_hash_validated"] = matches
            if not matches:
                # A retained earlier attempt can predate a later source repair.
                # Preserve it, but never credit it to the current checkout.
                entry["reported_status"] = status
                status = entry["status"] = "source_hash_mismatch_not_credited"
                entry["not_credited_reason"] = "Recorded successful source does not match the current source hash"
        item = self.records.get(source)
        if item is None:
            self.nonbaseline.append(dict(entry, source=source))
            return entry
        accepted = None
        if status == "passed":
            if source_hash == item["expected_compiled_source_sha256"] and item.get("symlink_matches_baseline", True):
                accepted = "passed_baseline_source"
            else:
                accepted = "passed_modified_symlink" if item["mode"] == "120000" else "passed_modified_source"
                entry["modification_boundary"] = "Current source verified; this is not credit for unchanged baseline bytes"
        entry["source_acceptance"] = accepted
        bucket = "attempts" if profile == item["expected_profile"] else "compatibility_attempts"
        item[bucket].append(entry)
        return entry

    def audit(self):
        root = self.args.audit.resolve()
        if (root / "fresh").is_dir():
            root = root / "fresh"
        require(root.is_dir(), "Missing fresh audit receipt directory")
        # Summary JSONs can be stale; only per-group receipts and explicit
        # histories feed coverage. Preserve additional raw attempt records.
        for path in sorted(root.rglob("*")):
            if path.is_file() and (path.suffix == ".log" or
                                   (path.name.startswith("receipt") and path.suffix == ".json")):
                self.bundle.add(path, "audit/fresh/" + path.relative_to(root).as_posix())
        for path in sorted((root / "diagnostics").rglob("*")):
            if path.is_file() and path.suffix in {".json", ".lean", ".py"}:
                self.bundle.add(path, "audit/fresh/" + path.relative_to(root).as_posix())
        for name in ("environment.json", "theorem-boundaries.json"):
            path = root / name
            if path.is_file():
                self.bundle.add(path, "audit/fresh/" + name)
        seen, groups = set(), []

        def consume(path, live=False):
            require(path.is_file(), f"Missing prior receipt: {path}")
            relative = path.relative_to(root).as_posix()
            if relative in seen:
                return
            seen.add(relative)
            data, ref = self.bundle.load(path, "audit/fresh/" + relative)
            if live:
                require(data["status"] not in NONTERMINAL, f"Audit group is still running: {data['project']}")
            profile = compiler_profile(data["compiler_version"], data["lean"])
            for prior in data.get("prior_attempts", []):
                consume(relocated_path(root, prior["receipt"], "fresh"))
            for row in data["modules"]:
                log = None
                if row.get("log"):
                    log = relocated_path(root, row["log"], "fresh")
                    if "attempts" in Path(relative).parts:
                        old = PurePosixPath(row["log"])
                        require(not old.is_absolute() and old.parts[0] == data["project"], "Unexpected archived audit log layout")
                        log = path.parent / Path(*old.parts[1:])
                self.attempt(row["source"], profile, row, ref, log,
                             "audit/fresh/" + log.relative_to(root).as_posix() if log is not None else None,
                             row.get("log_sha256"), origin="audit", project=data["project"], live_receipt=live)
            if live:
                groups.append({"project": data["project"], "status": data["status"], "profile": profile,
                               "receipt": ref, "recorded_modules": len(data["modules"]),
                               "prior_attempts": len(data.get("prior_attempts", []))})

        live = sorted(root.glob("*/receipt.json"))
        require(live, "No live audit group receipts found")
        for path in live:
            consume(path, live=True)
        self.summaries["audit_groups"] = groups
        exclusions = root / "explicit-exclusions.json"
        if exclusions.exists():
            data, ref = self.bundle.load(exclusions, "audit/fresh/explicit-exclusions.json")
            self.summaries["explicit_exclusions_receipt"] = ref
            for row in data:
                if row.get("source"):
                    source = repo_source(row["source"])
                    if source in self.records:
                        self.records[source]["declared_exclusion"] = {k: v for k, v in row.items() if k != "source"}
        route = root / "route-print-axioms.json"
        if route.exists():
            data, ref = self.bundle.load(route, "audit/fresh/route-print-axioms.json")
            require(len(data["checks"]) == data["printed_checks"], "Route named-audit count mismatch")
            require(len({x["declaration"] for x in data["checks"]}) == data["distinct_named_declarations"],
                    "Route distinct named-audit count mismatch")
            for check in data["checks"]:
                self.bundle.add(root / check["log"], "audit/fresh/" + check["log"], check["log_sha256"])
                require(set(check["axioms"]) <= ALLOWED_AXIOMS, "Unexpected route named-audit axiom")
            self.summaries["route_named_axiom_checks"] = {
                "receipt": ref, "printed_checks": data["printed_checks"], "distinct_named_declarations": data["distinct_named_declarations"],
                "scope": "Explicitly named declarations only; not an exhaustive all-constant audit"}
        for directory in (root, root.parent, self.args.regression.resolve().parent):
            for name in ("fresh_replay.py", "fresh_standalone.py", "fresh_coverage.py", "final_factor_retry_4000.py"):
                path = directory / name
                if path.is_file():
                    self.bundle.add(path, f"audit/scripts/{file_sha(path)[:12]}-{name}")

    def shared(self):
        data, ref = self.bundle.load(self.output / "shared-receipt.json", "shared/shared-receipt.json")
        require(data["status"] == "passed", "Shared core receipt is not successful")
        profile = compiler_profile(data["lean"])
        build = self.output / "shared-build.log"
        build_ref = self.bundle.add(build, "shared/shared-build.log", data.get("build_log_sha256"))
        text = re.sub(r"\x1b\[[0-9;]*m", "", build.read_text())
        require("Build completed successfully" in text, "Shared core build has no success terminator")
        built = sorted(set(re.findall(r"(?m)^.*?\[\d+/\d+\] Built ([\w.]+) ", text)))
        credited = []
        for relative, expected in data["sources_sha256"].items():
            require(file_sha(self.repo / LEAN_ROOT / relative) == expected, "Shared core source hash changed: " + relative)
        for module in built:
            relative = module.replace(".", "/") + ".lean"
            if relative not in data["sources_sha256"]:
                continue
            self.attempt(relative, profile, {"module": module, "status": "passed", "exit_code": 0,
                         "source_sha256": data["sources_sha256"][relative]}, ref,
                         build, "shared/shared-build.log", data.get("build_log_sha256"),
                         log_hash_captured_now=True, origin="shared_core_explicit_built_target")
            credited.append(module)
        axioms = self.output / "shared-axioms.log"
        audit_ref = self.bundle.add(axioms, "shared/shared-axioms.log", data.get("axiom_log_sha256"))
        count = self.check_axiom_log(axioms)
        require(count == data["audited_theorem_constants"], "Shared core axiom count mismatch")
        self.bundle.add(self.repo / LEAN_ROOT / "AuditAll.lean", "shared/AuditAll.lean", data["sources_sha256"]["AuditAll.lean"])
        self.summaries["shared_core"] = {"receipt": ref, "build_log": build_ref, "axiom_log": audit_ref,
            "explicit_built_source_targets": len(credited), "modules": credited, "audited_theorem_constants": count,
            "note": "Lake job totals and source hashes without an explicit Built target do not add source coverage"}

    @staticmethod
    def axiom_entries(path, prefix="AUDIT"):
        text = Path(path).read_text(errors="replace")
        entries = re.findall(r"(?m)^" + re.escape(prefix) + r" ([^:\n]+): \[([^]]*)\]", text)
        end = re.findall(r"(?m)^" + re.escape(prefix) + r"_COMPLETE (\d+) theorem constants; approved dependencies only", text)
        require(len(end) == 1 and int(end[0]) == len(entries), "Incomplete exhaustive axiom log: " + str(path))
        require(len({name for name, _ in entries}) == len(entries), "Duplicate audited theorem names")
        result = {}
        for name, axioms in entries:
            found = {x.strip() for x in axioms.split(",") if x.strip()}
            require(found <= ALLOWED_AXIOMS, "Unexpected axiom dependency: " + name)
            result[name] = sorted(found)
        return result

    @staticmethod
    def recorded_axiom_entries(entries):
        result = {}
        for entry in entries:
            require(entry["name"] not in result, "Duplicate recorded theorem name")
            require(set(entry["axioms"]) <= ALLOWED_AXIOMS, "Unexpected recorded axiom dependency")
            result[entry["name"]] = sorted(set(entry["axioms"]))
        return result

    @staticmethod
    def check_axiom_log(path):
        return len(Reconciler.axiom_entries(path))

    def orbit_repair_validation(self, root, receipt):
        path = root / "module-audit-validation.json"
        validation, ref = self.bundle.load(path, "orbit/module-audit-validation.json")
        require(validation["status"] == "passed" and validation["exact_reference_name_and_axiom_match"] is True,
                "Module-aware orbit audit has no successful coverage validation")
        driver = root / "module_audit33.py"
        driver_ref = self.bundle.add(driver, "orbit/module_audit33.py", validation["driver_sha256"])
        source = relocated_path(root, validation["source"], "fresh33")
        source_ref = self.bundle.add(source, "orbit/" + source.relative_to(root).as_posix(), validation["source_sha256"])
        reference = relocated_path(root, validation["reference_log"], "fresh33")
        reference_ref = self.bundle.add(reference, "orbit/" + reference.relative_to(root).as_posix(), validation["reference_log_sha256"])
        log = relocated_path(root, validation["log"], "fresh33")
        log_ref = self.bundle.add(log, "orbit/" + log.relative_to(root).as_posix(), validation["log_sha256"])
        full_reference = self.axiom_entries(reference)
        actual = self.axiom_entries(log, "REFERENCE")
        module = validation["reference_module"]
        expected = {n: a for n, a in full_reference.items()
                    if n.startswith((module + ".", "_private." + module + "."))}
        require(expected and actual == expected, "Reference name/axiom sets differ between the two actual logs")
        require(self.recorded_axiom_entries(validation["expected"]) == expected and
                self.recorded_axiom_entries(validation["actual"]) == actual,
                "Module-aware validation arrays disagree with the actual logs")
        private = sum(n.startswith("_private.") for n in expected)
        generated = sum(any(marker in n for marker in ("._proof_", ".eq_", "._simp_")) for n in expected)
        require(private > 0 and private == validation["private_reference_count"] and
                generated == validation["generated_reference_count"], "Private/generated reference coverage mismatch")
        attempts = [a for g in receipt["groups"] for a in g.get("audit_attempts", []) if a["status"] == "passed"]
        old = [a for a in attempts if a.get("log_sha256") == validation["reference_log_sha256"]]
        require(old and all(a["audited_theorem_constant_count"] == len(full_reference) and
                           self.recorded_axiom_entries(a["theorem_constants"]) == full_reference for a in old),
                "Full reference log does not match its prior successful audit receipt")
        repaired = [a for a in attempts if a.get("audit_method") == "module_import_all_local_targets" and
                    a.get("log_sha256") == validation["log_sha256"]]
        require(repaired and all(a.get("coverage_validation_sha256") == file_sha(path) and
                                a["repair_driver_sha256"] == validation["driver_sha256"] and
                                a["source_sha256_after"] == validation["source_sha256"] for a in repaired),
                "Reference validation is not bound to its successful repaired audit attempt")
        summary = {"receipt": ref, "driver": driver_ref, "source": source_ref,
            "reference_log": reference_ref, "validation_log": log_ref,
            "full_reference_audit_theorem_constants": len(full_reference),
            "matching_reference_theorem_constants": len(actual), "private_reference_count": private,
            "generated_reference_count": generated, "reference_module": module,
            "validation_sha256": file_sha(path), "driver_sha256": validation["driver_sha256"],
            "scope": "Both complete logs independently establish identical reference names and axiom sets; reference names are not added again to group totals"}
        return summary

    @staticmethod
    def check_repaired_imports(group, receipt, attempt, source, audit):
        modules = attempt["audited_modules"]
        require(len(modules) == len(set(modules)) and set(modules) == {f["module"] for f in group["files"]},
                "Repaired audit does not cover the full local group")
        require(all(f["status"] == "passed" for f in group["files"]), "Repaired audit group has unsuccessful sources")
        artifacts, oleans = attempt["imported_artifact_sha256"], attempt["imported_olean_sha256"]
        require(set(artifacts) == set(oleans) and set(modules) <= set(artifacts), "Repaired audit import fingerprints disagree")
        text = source.read_text()
        imports = re.findall(r"(?m)^import all ([\w.]+)\s*$", text)
        require(text.startswith("module\n") and len(imports) == len(set(imports)) and set(imports) == set(artifacts),
                "Repaired audit source header differs from its recorded imports")
        selected = re.search(r"let modules\s*:\s*Array String\s*:=\s*#(\[[^]]*\])", text)
        require(selected is not None and set(json.loads(selected.group(1))) == set(modules), "Repaired audit selects different modules")
        local = {f["module"]: f for f in group["files"]}
        all_files = [f for g in receipt["groups"] for f in g["files"]]
        for module, hashes in artifacts.items():
            require([h for p, h in hashes.items() if p.endswith(".olean")] == [oleans[module]], "Imported primary object fingerprint mismatch")
            candidates = [local[module]] if module in local else [f for f in all_files if f["module"] == module]
            require(any(a["status"] == "passed" and a.get("olean_sha256") == oleans[module]
                        for f in candidates for a in f.get("attempts", [])),
                    "Imported object fingerprint has no matching successful source compilation")
        audit["imported_modules"] = sorted(artifacts)
        audit["imported_artifact_fingerprint_count"] = sum(len(x) for x in artifacts.values())
        audit["primary_object_hashes_match_source_compilation_receipts"] = True

    def orbit_archived_audit_sources(self, root, receipt):
        manifest = root / "final-validation.json"
        if not manifest.exists():
            return {}
        data, ref = self.bundle.load(manifest, "orbit/final-validation.json")
        require(data["status"] == "validated" and not data["errors"], "Orbit final validation reports errors")
        groups = {g["project"]: g for g in receipt["groups"]}
        result = {}
        for row in data.get("generated_audit_source_archives", []):
            key = (row["project"], row["attempt"])
            require(key not in result and 1 <= row["attempt"] <= len(groups[row["project"]]["audit_attempts"]),
                    "Invalid generated audit source archive index")
            attempt = groups[row["project"]]["audit_attempts"][row["attempt"] - 1]
            require(row["sha256"] == attempt["source_sha256_before"], "Archived audit source differs from its compiled source")
            path = relocated_path(root, row["path"], "fresh33")
            self.bundle.add(path, "orbit/" + path.relative_to(root).as_posix(), row["sha256"])
            result[key] = path
        expected_attempts = {(g["project"], i) for g in receipt["groups"]
                             for i in range(1, len(g.get("audit_attempts", [])) + 1)}
        require(set(result) == expected_attempts, "Generated audit source archive does not cover every attempt")
        archived_directory = root / "generated-audit-sources"
        require(set(archived_directory.rglob("*.lean")) == {p for p in result.values() if p.is_relative_to(archived_directory)},
                "Generated audit source directory differs from its hash manifest")
        for recorded, expected in data.get("logs_sha256", {}).items():
            log = relocated_path(root, recorded, "fresh33")
            self.bundle.add(log, "orbit/" + log.relative_to(root).as_posix(), expected)
        self.summaries["orbit_final_validation"] = {"receipt": ref, "archived_audit_sources_validated": len(result),
            "log_hashes_validated": len(data.get("logs_sha256", {})),
            "compiled_artifact_fingerprints_recorded": len(data.get("compiled_artifacts", {})),
            "artifact_scope": "Artifact fingerprints are preserved as recorded evidence; binaries are not packaged"}
        return result

    def orbit(self):
        root = self.args.orbit.resolve()
        # Preserve the complete durable preparation/replay provenance, including
        # relocation journals and earlier pass snapshots, without runtime binaries.
        for path in sorted(root.iterdir()):
            if path.is_file() and not path.is_symlink() and path.suffix in {".json", ".jsonl", ".py", ".lean", ".txt", ".md"}:
                self.bundle.add(path, "orbit/" + path.name)
        if not (root / "replay-receipt.json").exists():
            blocked, ref = self.bundle.load(root / "replay-blocked.json", "orbit/replay-blocked.json")
            require(blocked.get("status") == "blocked_by_environment" and blocked.get("terminal") is True and
                    blocked.get("target_sources_compiled") == 0 and bool(blocked.get("reason")),
                    "Absent orbit replay needs an explicit terminal environment block with zero source credit")
            snapshot, snapshot_ref = self.bundle.load(root / "source-snapshot.json", "orbit/source-snapshot.json",
                                                      blocked.get("source_snapshot_sha256"))
            require(snapshot["files_count"] == 58 and snapshot["groups_count"] == 21, "Blocked orbit scope changed")
            for filename in ("sources-provision.json", "runtime-provision.json", "cache-provision.json", "setup-paused.json",
                             "claim-boundaries.json", "replay33.py", "prepare_cache33.py", "provision33.py",
                             "source-snapshot.before-version-check.json"):
                if (root / filename).is_file():
                    self.bundle.add(root / filename, "orbit/" + filename)
            for folder, suffixes in (("cache-logs", {".log"}), ("logs", {".log"}),
                                     ("controls", {".py", ".json", ".diff", ".patch"})):
                self.bundle.tree(root / folder, "orbit/" + folder, suffixes)
            self.summaries["orbit"] = {"status": "blocked_by_environment", "receipt": ref,
                "source_snapshot": snapshot_ref, "expected_groups": 21, "expected_files": 58,
                "target_source_credit": 0, "groups": [],
                "scope": "Environment preparation stopped before a target replay receipt; no source success is inferred"}
            return
        data, ref = self.bundle.load(root / "replay-receipt.json", "orbit/replay-receipt.json")
        require(data["status"] not in NONTERMINAL, "Lean 4.33 replay is still running")
        profile = compiler_profile(data["lean"], "v4.33.1")
        for filename, key in (("source-snapshot.json", "source_snapshot_sha256"),
                              ("sources-provision.json", "dependency_provision_sha256"),
                              ("runtime-provision.json", "runtime_provision_sha256"),
                              ("replay33.py", "script_sha256")):
            self.bundle.add(root / filename, "orbit/" + filename, data[key])
        snapshot = json.loads((root / "source-snapshot.json").read_text())
        expected = {(g["project"], f["module"]): f for g in snapshot["groups"] for f in g["files"]}
        snapshot_groups = {g["project"]: g for g in snapshot["groups"]}
        require(len({g["project"] for g in data["groups"]}) == len(data["groups"]), "Duplicate orbit group receipt")
        require(len(expected) == snapshot["files_count"] == 58, "Lean 4.33 source snapshot scope changed")
        for folder, suffixes in (("logs", {".log"}), ("audits", {".lean"}), ("targets", {".lean"}),
                                 ("cache-logs", {".log"}), ("controls", {".py", ".json", ".diff", ".patch"})):
            self.bundle.tree(root / folder, "orbit/" + folder, suffixes)
        for filename in ("prepare_cache33.py", "provision33.py", "cache-provision.json", "claim-boundaries.json",
                         "source-snapshot.before-version-check.json"):
            if (root / filename).is_file():
                self.bundle.add(root / filename, "orbit/" + filename)
        repaired = [a for g in data["groups"] for a in g.get("audit_attempts", [])
                    if a.get("audit_method") == "module_import_all_local_targets" and a["status"] == "passed"]
        repair_validation = self.orbit_repair_validation(root, data) if repaired else None
        archived_sources = self.orbit_archived_audit_sources(root, data)
        self.bundle.tree(root / "generated-audit-sources", "orbit/generated-audit-sources", {".lean"})
        groups = []
        for group in data["groups"]:
            require(group["lean_version"] == profile, "Lean 4.33 group profile mismatch")
            full_modules = {f["module"] for f in snapshot_groups[group["project"]]["files"]}
            recorded_modules = [f["module"] for f in group["files"]]
            require(len(recorded_modules) == len(set(recorded_modules)), "Duplicate orbit source row")
            for row in group["files"]:
                original = expected[(group["project"], row["module"])]
                require(row["source_sha256"] == original["source_sha256"], "Orbit row/snapshot hash mismatch")
                attempts = row.get("attempts", []) or [{"status": row["status"], "blocked_by": row.get("blocked_by", [])}]
                for number, attempt in enumerate(attempts, 1):
                    result = dict(attempt, module=row["module"], source_sha256=row["source_sha256"])
                    if result["status"] == "passed":
                        require(attempt["source_sha256_before"] == attempt["source_sha256_after"] == row["source_sha256"],
                                "Orbit successful source changed during compilation")
                        saved = root / "targets" / group["project"] / row["relative_path"]
                        require(file_sha(saved) == row["source_sha256"], "Orbit saved source hash mismatch")
                    log = relocated_path(root, attempt["log"], "fresh33") if attempt.get("log") else None
                    self.attempt(row["source"], profile, result, ref, log,
                                 "orbit/" + log.relative_to(root).as_posix() if log is not None else None,
                                 attempt.get("log_sha256"), origin="orbit", project=group["project"], attempt_number=number)
            audits = []
            for number, attempt in enumerate(group.get("audit_attempts", []), 1):
                log = relocated_path(root, attempt["log"], "fresh33")
                log_ref = self.bundle.add(log, "orbit/" + log.relative_to(root).as_posix(), attempt["log_sha256"])
                audit = {"status": attempt["status"], "attempt_number": number, "log": log_ref,
                         "audited_modules": attempt.get("audited_modules", [])}
                if attempt["status"] == "passed":
                    require(attempt["source_sha256_before"] == attempt["source_sha256_after"], "Generated orbit audit source changed while compiling")
                    logged = self.axiom_entries(log)
                    audit["theorem_constants"] = len(logged)
                    require(audit["theorem_constants"] == attempt["audited_theorem_constant_count"], "Orbit exhaustive audit count mismatch")
                    require(self.recorded_axiom_entries(attempt["theorem_constants"]) == logged,
                            "Orbit audit receipt names/axioms differ from its actual log")
                    current = (relocated_path(root, attempt["source"], "fresh33") if attempt.get("source") else
                               root / "audits" / group["project"] / "Fresh33Audit.lean")
                    archived = archived_sources.get((group["project"], number))
                    if not attempt.get("source") and archived is not None:
                        current = archived
                    audit["generated_source_hash_matches_saved_file"] = current.is_file() and file_sha(current) == attempt["source_sha256_after"]
                    if audit["generated_source_hash_matches_saved_file"]:
                        audit["source"] = self.bundle.add(current, "orbit/" + current.relative_to(root).as_posix(),
                                                          attempt["source_sha256_after"])
                    if attempt.get("audit_method") == "module_import_all_local_targets":
                        require(repair_validation is not None and audit["generated_source_hash_matches_saved_file"],
                                "Repaired orbit audit lacks validated, unchanged source")
                        driver = relocated_path(root, attempt["repair_driver"], "fresh33")
                        require(attempt["repair_driver_sha256"] == repair_validation["driver_sha256"], "Audit repair driver changed")
                        audit["repair_driver"] = self.bundle.add(driver, "orbit/" + driver.relative_to(root).as_posix(),
                                                                 attempt["repair_driver_sha256"])
                        if attempt.get("coverage_validation_sha256"):
                            require(attempt["coverage_validation_sha256"] == repair_validation["validation_sha256"],
                                    "Repaired audit validation fingerprint mismatch")
                        audit["audit_method"] = attempt["audit_method"]
                        audit["coverage_validation"] = repair_validation["receipt"]
                        audit["coverage_validation_binding"] = ("receipt_sha256" if attempt.get("coverage_validation_sha256")
                                                                 else "same_validated_driver_sha256")
                        self.check_repaired_imports(group, data, attempt, current, audit)
                    # An earlier audit may have a different module set. Preserve
                    # its log without claiming its overwritten source is present.
                audits.append(audit)
            all_sources_passed = (set(recorded_modules) == full_modules and all(
                f["status"] == "passed" and f.get("attempts") and f["attempts"][-1]["status"] == "passed"
                for f in group["files"]))
            complete_audits = [a for a in audits if a["status"] == "passed" and
                               len(a["audited_modules"]) == len(full_modules) and set(a["audited_modules"]) == full_modules]
            accepted = complete_audits[-1] if complete_audits and all_sources_passed else None
            if group["status"] == "compiled_and_audited":
                require(accepted is not None, "A fully audited orbit group lacks all snapshotted files or a complete successful audit")
            groups.append({"project": group["project"], "status": group["status"], "receipt": ref,
                           "recorded_files": len(group["files"]), "audit_attempts": audits,
                           "all_snapshotted_sources_passed": bool(all_sources_passed),
                           "accepted_audit_attempt_number": accepted["attempt_number"] if accepted else None,
                           "accepted_audit_theorem_constants": accepted["theorem_constants"] if accepted else 0})
        mismatches = data.get("origin_source_hash_mismatches_at_completion", [])
        counted_groups = sum(g["accepted_audit_attempt_number"] is not None for g in groups)
        counted_constants = sum(g["accepted_audit_theorem_constants"] for g in groups)
        successful_files = sum(f["status"] == "passed" for g in data["groups"] for f in g["files"])
        if data.get("summary"):
            require(counted_groups == data["summary"]["complete_groups"] and
                    counted_constants == data["summary"]["audited_theorem_constants_including_generated"] and
                    successful_files == data["summary"]["successful_files"], "Orbit terminal summary does not reconcile")
        self.summaries["orbit"] = {"status": data["status"], "receipt": ref, "groups": groups,
            "expected_groups": snapshot["groups_count"], "expected_files": snapshot["files_count"],
            "successful_files": successful_files, "complete_audited_groups": counted_groups,
            "audited_theorem_constants_counted_once": counted_constants,
            "origin_source_hash_mismatches_at_completion": [repo_source(p) for p in mismatches],
            "control_hash_mismatches_at_completion": data.get("control_hash_mismatches_at_completion", [])}
        if repair_validation is not None:
            self.summaries["orbit"]["module_audit_coverage_validation"] = repair_validation

    def grid(self):
        root, logdir = self.args.grid.resolve(), self.args.grid_log.resolve()
        require(logdir.parent == root, "--grid-log must select one log directory inside --grid")
        prepared, prepared_ref = self.bundle.load(root / "prepared.json", "grid/prepared.json")
        require(prepared["patch_matches_exactly"] and prepared["affected_module_count"] == 82,
                "Grid preparation does not identify the exact 82-module patched closure")
        require(len(prepared["compile_order"]) == len(set(prepared["compile_order"])) == 82, "Grid engine closure has duplicate or missing modules")
        require({r["module"] for r in prepared["engine_source_records"] if r["rebuild"]} == set(prepared["compile_order"]),
                "Grid source records disagree with its affected closure")
        require(len(prepared["grid_order"]) == len(set(prepared["grid_order"])) == 7, "Grid baseline source count changed")
        # Retain diagnosed infrastructure failures without adding their
        # steps to the selected run's source-coverage totals.
        self.bundle.tree(root / "history", "grid/history", {".json", ".py", ".log", ".md"})
        for controller in sorted(root.glob("controller*.log")):
            self.bundle.add(controller, "grid/" + controller.name)
        prior_attempts = []
        for previous in sorted(root.glob("logs-*")):
            if not previous.is_dir() or previous == logdir:
                continue
            previous_path = previous / ("receipt.json" if (previous / "receipt.json").exists() else "progress.json")
            if not previous_path.is_file():
                continue
            earlier, earlier_ref = self.bundle.load(previous_path, "grid/" + previous.name + "/" + previous_path.name)
            require(earlier["status"] not in NONTERMINAL, "Prior grid attempt is still running")
            compiler_profile(earlier["compiler"], "v4.35.0")
            self.bundle.tree(previous, "grid/" + previous.name, {".json", ".log"})
            saved_drivers = [path for path in (root / "history").rglob("replay_grid_cost.py")
                             if file_sha(path) == earlier["runner_sha256"]]
            if earlier["runner_sha256"] == file_sha(root / "replay_grid_cost.py"):
                saved_drivers.append(root / "replay_grid_cost.py")
            require(saved_drivers, "Prior grid runner fingerprint has no retained matching source")
            for step in earlier.get("steps", []):
                self.bundle.add(previous / step["log"], "grid/" + previous.name + "/" + step["log"], step["log_sha256"])
            prior_attempts.append({"receipt": earlier_ref, "status": earlier["status"],
                "current_module": earlier.get("current_module"), "failure": earlier.get("failure"),
                "runner": ARCHIVE + "#grid/" + saved_drivers[0].relative_to(root).as_posix(),
                "runner_sha256": earlier["runner_sha256"],
                "scope": "Retained prior attempt; no source coverage is added from this entry"})
        for filename in ("replay_grid_cost.py", "driver.patch", "actual.patch", "README.md"):
            if (root / filename).is_file():
                self.bundle.add(root / filename, "grid/" + filename,
                                prepared["patch_sha256"] if filename.endswith(".patch") else None)
        for row in prepared["engine_source_records"]:
            if row["rebuild"]:
                self.bundle.add(root / "engine" / row["path"], "grid/engine/" + row["path"], row["sha256"])
        for module, expected in prepared["grid_sources"].items():
            self.bundle.add(root / "grid" / (module + ".lean"), "grid/grid/" + module + ".lean", expected)
        path = logdir / ("receipt.json" if (logdir / "receipt.json").exists() else "progress.json")
        prefix = "grid/" + logdir.name
        data, ref = self.bundle.load(path, prefix + "/" + path.name)
        require(data["status"] not in NONTERMINAL, "Selected grid replay has no terminal result")
        require(data["preparation_sha256"] == file_sha(root / "prepared.json"), "Grid preparation fingerprint mismatch")
        require(data["runner_sha256"] == file_sha(root / "replay_grid_cost.py"), "Grid runner fingerprint mismatch")
        profile = compiler_profile(data["compiler"], "v4.35.0")
        self.bundle.tree(logdir, prefix, {".json", ".log"})
        resume = None
        if "resume_driver_sha256" in data:
            require(data.get("resume_driver") == "resume_grid_cost_4000.py", "Unexpected grid continuation driver")
            driver_ref = self.bundle.add(root / data["resume_driver"], "grid/" + data["resume_driver"],
                                         data["resume_driver_sha256"])
            driver_snapshot_ref = self.bundle.add(logdir / data["resume_driver"], prefix + "/" + data["resume_driver"],
                                                  data["resume_driver_sha256"])
            prior_path = relocated_path(root, data["prior_progress"], "grid-cost-replay")
            require(prior_path.name == "progress.json" and prior_path.parent.parent == root and
                    prior_path.parent != logdir, "Grid continuation does not identify a distinct retained prior progress")
            prior, prior_ref = self.bundle.load(prior_path, "grid/" + prior_path.relative_to(root).as_posix(),
                                                data["prior_progress_sha256"])
            require(prior["status"] not in NONTERMINAL, "Grid continuation refers to a nonterminal prior attempt")
            require(prior["runner_sha256"] == data["runner_sha256"] and
                    prior["preparation_sha256"] == data["preparation_sha256"] and
                    prior["compiler"] == data["compiler"], "Grid continuation changed prior controls or compiler")
            require(any(attempt["receipt"] == prior_ref for attempt in prior_attempts),
                    "Grid continuation prior progress is missing from preserved history")
            carried_indices, fresh_modules = set(), []
            for row in data["steps"]:
                execution = row.get("execution")
                require(execution in {"carried_forward", "fresh"}, "Grid continuation step has no execution provenance")
                if execution == "carried_forward":
                    index = row.get("original_step_index")
                    require(type(index) is int and 0 <= index < len(prior["steps"]), "Invalid carried grid step index")
                    require(index not in carried_indices, "Grid continuation carries one prior step more than once")
                    carried_indices.add(index)
                    original = prior["steps"][index]
                    require(original["exit_code"] == 0, "Grid continuation carries an unsuccessful prior step")
                    require(all(key in row and row[key] == value for key, value in original.items()),
                            "Carried grid record changed an original field: " + row.get("module", "<missing>"))
                    require(row["memory_mb"] == prior["memory_mb"] == 2500 and
                            row["module_timeout_seconds"] == prior["module_timeout_seconds"] == 180 and
                            "-M2500" in row["command"] and "-j1" in row["command"],
                            "Carried grid command limits disagree with the original attempt")
                else:
                    require("original_step_index" not in row, "Fresh grid step also claims a prior step index")
                    require(row["kind"] == ("audit" if row["module"] == "GridReplayAudit" else "grid"),
                            "Unexpected fresh grid continuation step kind")
                    require(row["memory_mb"] == 4000 and row["module_timeout_seconds"] == 180 and
                            "-M4000" in row["command"] and "-j1" in row["command"],
                            "Fresh grid command limits disagree with the bounded continuation")
                    fresh_modules.append(row["module"])
            expected_carried = {index for index, row in enumerate(prior["steps"]) if row["exit_code"] == 0}
            require(carried_indices == expected_carried and len(carried_indices) == 87,
                    "Grid continuation must preserve exactly all 87 successful prior records")
            expected_fresh = ["InputRate", "AbundanceDirection", "GridReplayAudit"]
            require(fresh_modules == expected_fresh[:len(fresh_modules)],
                    "Grid continuation dispatched outside its three-module fresh scope")
            if data["status"] == "passed":
                require(fresh_modules == expected_fresh and len(data["steps"]) == 90,
                        "Successful grid continuation omits a required fresh step")
            require(data["carried_forward_steps"] == len(carried_indices) and data["fresh_steps"] == len(fresh_modules),
                    "Grid continuation execution counts do not reconcile")
            require(data["memory_mb"] == 4000 and data["module_timeout_seconds"] == 180 and data["jobs"] == 1,
                    "Grid continuation limits changed")
            resume = {"driver": driver_ref, "driver_snapshot": driver_snapshot_ref,
                "driver_sha256": data["resume_driver_sha256"], "prior_progress": prior_ref,
                "prior_progress_sha256": data["prior_progress_sha256"],
                "carried_forward_records": len(carried_indices), "fresh_records": len(fresh_modules),
                "fresh_modules": fresh_modules, "original_fields_preserved_exactly": True,
                "carried_memory_mb": 2500, "fresh_memory_mb": 4000, "module_timeout_seconds": 180,
                "scope": "87 earlier successful compilations retained with original fields; only the three listed modules freshly dispatched"}
        require(len(data["steps"]) == len({row["module"] for row in data["steps"]}),
                "Grid selected receipt counts one module more than once")
        engine = {r["module"]: r for r in prepared["engine_source_records"]}
        upstream, completed, audits, grid_statuses = [], set(), [], []
        warning_counts = {kind: {"recorded_occurrences": 0, "diagnostic_headers": 0,
                                 "nondiagnostic_occurrences": 0} for kind in ("engine", "grid", "audit")}
        for row in data["steps"]:
            key = (row["kind"], row["module"])
            require(key not in completed, "Duplicate grid replay step")
            completed.add(key)
            log = logdir / row["log"]
            log_ref = self.bundle.add(log, prefix + "/" + row["log"], row["log_sha256"])
            text = self.bundle.members[log_ref.split("#", 1)[1]].decode(errors="replace")
            occurrences = text.count("warning:")
            headers = sum(bool(re.match(r"^(?:warning:|.+:\d+:\d+: warning:)", line)) for line in text.splitlines())
            require(row["warning_count"] == occurrences, "Grid recorded warning occurrences disagree with its log")
            require(row["kind"] in warning_counts, "Unexpected grid warning source kind")
            warning_counts[row["kind"]]["recorded_occurrences"] += occurrences
            warning_counts[row["kind"]]["diagnostic_headers"] += headers
            warning_counts[row["kind"]]["nondiagnostic_occurrences"] += occurrences - headers
            expected_object = row["module"].replace(".", "/") + ".olean"
            has_object = any(o["path"] == expected_object and o["bytes"] > 0 for o in row["objects"])
            status = ("passed" if has_object else "missing_compiled_object") if row["exit_code"] == 0 else (
                "process_terminated" if row["exit_code"] < 0 else "compiler_error")
            result = dict(row, status=status)
            if row["kind"] == "engine":
                require(row["module"] in prepared["compile_order"], "Grid engine step outside affected closure")
                require(row["source_sha256"] == engine[row["module"]]["sha256"], "Grid engine source hash mismatch")
                upstream.append({"module": row["module"], "status": status, "receipt": ref, "log": log_ref,
                                 "source_sha256": row["source_sha256"], "exit_code": row["exit_code"]})
            elif row["kind"] == "grid":
                require(row["module"] in prepared["grid_order"], "Unexpected baseline grid source")
                require(row["source_sha256"] == prepared["grid_sources"][row["module"]], "Grid source hash mismatch")
                self.attempt("projects/grid-cost/" + row["module"] + ".lean", profile, result, ref,
                             log, prefix + "/" + row["log"], row["log_sha256"], origin="grid", project="grid-cost")
                grid_statuses.append(status)
            else:
                require(row["kind"] == "audit" and row["module"] == "GridReplayAudit", "Unexpected grid step kind")
                require(row["source_sha256"] == prepared["grid_sources"][row["module"]], "Grid audit source hash mismatch")
                audits.append({"status": status, "log": log_ref})
        current = data.get("current_module")
        if current and current not in {module for _, module in completed}:
            failure = data.get("failure", "")
            status = "timeout" if failure.startswith("TimeoutExpired(") else (
                "interrupted" if failure.startswith("KeyboardInterrupt(") else "failed_without_compiler_result")
            log = logdir / data["current_log"] if data.get("current_log") else None
            log_ref = self.bundle.add(log, prefix + "/" + log.name) if log and log.is_file() else None
            record = {"module": current, "status": status, "receipt": ref, "log": log_ref,
                      "note": "No terminal compiler exit code was recorded; status follows the harness exception"}
            if current in prepared["compile_order"]:
                upstream.append(record)
            elif current in prepared["grid_order"]:
                self.attempt("projects/grid-cost/" + current + ".lean", profile,
                             dict(record, source_sha256=prepared["grid_sources"][current]), ref,
                             log, prefix + "/" + log.name if log else None, origin="grid", project="grid-cost")
                grid_statuses.append(status)
            elif current == "GridReplayAudit":
                audits.append(record)
        if data["status"] == "passed":
            require({m for kind, m in completed if kind == "engine"} == set(prepared["compile_order"]), "Successful grid receipt omits engine modules")
            require({m for kind, m in completed if kind == "grid"} == set(prepared["grid_order"]), "Successful grid receipt omits baseline sources")
            require(len(audits) == 1 and audits[0]["status"] == "passed", "Successful grid receipt omits audit")
            require(all(a["status"] == "passed" for a in upstream) and all(s == "passed" for s in grid_statuses),
                    "Successful grid receipt contains an unsuccessful source step")
            names = [a["theorem"] for a in data["audit_records"]]
            require(len(names) == len(set(names)) and set(names) == set(prepared["audit_names"]), "Incomplete grid named axiom audit")
            audit_text = self.bundle.members[audits[0]["log"].split("#", 1)[1]].decode(errors="replace")
            for audit in data["audit_records"]:
                require(set(audit["axioms"]) <= ALLOWED_AXIOMS, "Unexpected grid axiom dependency")
                match = re.search(re.escape("'" + audit["theorem"] + "'") + r" depends on axioms: \[([^]]*)\]", audit_text)
                no_axioms = "'" + audit["theorem"] + "' does not depend on any axioms" in audit_text
                require(match is not None or no_axioms, "Missing grid theorem in audited log")
                logged = {x.strip() for x in match.group(1).split(",") if x.strip()} if match else set()
                require(logged == set(audit["axioms"]), "Grid audit receipt/log mismatch")
        self.summaries["grid"] = {"status": data["status"], "receipt": ref, "preparation": prepared_ref,
            "baseline_source_count": 7, "upstream_engine_modules_required": 82,
            "prior_attempts": prior_attempts,
            "upstream_engine_attempts": upstream, "audit_attempts": audits,
            "recorded_named_axiom_checks": len(data["audit_records"]),
            "warning_counts": warning_counts,
            "warning_count_method": "Preserve recorded warning: substring occurrences; count actual headers only at the start of warning: lines or file:line:column: warning: lines",
            "scope": "Only seven grid sources belong to the baseline denominator; engine modules are separate"}
        if resume is not None:
            self.summaries["grid"]["resume_provenance"] = resume

    def finish(self):
        regular, symlinks, compatibility, modified = [], [], set(), []
        for item in self.records.values():
            passed = [a for a in item["attempts"] if a.get("source_acceptance")]
            if passed:
                selected = passed[-1]
                require(file_sha(self.repo / item["path"]) == selected["source_sha256"],
                        "Accepted source changed during reconciliation: " + item["path"])
                item["status"] = selected["source_acceptance"]
                item["accepted_source_sha256"] = selected["source_sha256"]
                item["accepted_receipt"] = selected["receipt"]
                if item["status"] != "passed_baseline_source":
                    modified.append({"path": item["path"], "profile": item["expected_profile"],
                                     "baseline_compiled_source_sha256": item["expected_compiled_source_sha256"],
                                     "current_source_sha256": selected["source_sha256"], "receipt": selected["receipt"],
                                     "status": item["status"]})
            else:
                attempts = item["attempts"]
                item["status"] = attempts[-1]["status"] if attempts else "not_replayed"
                if item["status"] == "passed":
                    item["status"] = "passed_unapproved_source_not_credited"
            for attempt in item["compatibility_attempts"]:
                if attempt.get("source_acceptance"):
                    compatibility.add((item["path"], attempt["profile"]))
            (symlinks if item["mode"] == "120000" else regular).append(item)
        def counts(rows):
            return dict(sorted(collections.Counter(x["status"] for x in rows).items()))
        per_profile = {profile: counts([x for x in regular if x["expected_profile"] == profile])
                       for profile in sorted(self.inventory["profile_counts_regular"])}
        self.bundle.add(self.args.regression, "regression/" + self.args.regression.name)
        for filename in ("replay.py", "test_replay_sources.py"):
            self.bundle.add(self.repo / LEAN_ROOT / filename, "regression/" + filename)
        self.bundle.add(Path(__file__), "scripts/reconcile.py")
        trust = self.output / "baseline-trust-scan.json"
        if trust.exists():
            self.bundle.add(trust, "baseline/baseline-trust-scan.json")
        report = {"byline": "Dom the Developer", "baseline_commit": self.inventory["baseline_commit"],
            "evidence_kind": "Fresh source/profile/hash reconciliation; no retrospective success credit",
            "baseline_inventory": self.inventory_ref,
            "baseline_regular_files": len(regular), "baseline_symlink_entries": len(symlinks),
            "regular_status_counts": counts(regular), "symlink_status_counts": counts(symlinks),
            "regular_status_counts_by_profile": per_profile,
            "regular_files_credited": sum(x["status"] in {"passed_baseline_source", "passed_modified_source"} for x in regular),
            "regular_unchanged_files_verified": sum(x["status"] == "passed_baseline_source" for x in regular),
            "symlink_entries_credited": sum(x["status"] in {"passed_baseline_source", "passed_modified_symlink"} for x in symlinks),
            "unique_passed_compatibility_pairs_not_added_to_assigned_coverage": len(compatibility),
            "compatibility_pairs": [{"path": p, "profile": v} for p, v in sorted(compatibility)],
            "modified_baseline_sources_verified": sorted(modified, key=lambda x: x["path"]),
            "summaries": self.summaries, "nonbaseline_attempts": self.nonbaseline,
            "files": sorted(self.records.values(), key=lambda x: x["path"]),
            "limitations": ["Source compilation is distinct from proof of a proposition merely defined as a Prop value.",
                "Prepared dependency objects are reused; this reconciliation does not rebuild runtime or dependency libraries.",
                "Source coverage and the separately scoped axiom audits are not interchangeable."]}
        require(sum(report["regular_status_counts"].values()) == 444, "Coverage denominator mismatch")
        archive_tmp, archive_info = self.bundle.write(self.output / ARCHIVE)
        report["evidence_archive"] = archive_info
        output_tmp = self.output / "directory-coverage.json.pending"
        output_tmp.write_bytes(json_bytes(report))
        archive_tmp.replace(self.output / ARCHIVE)
        output_tmp.replace(self.output / "directory-coverage.json")
        return {k: v for k, v in report.items() if k not in {"files", "nonbaseline_attempts", "summaries"}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True, help="Repository checkout root")
    parser.add_argument("--audit", type=Path, required=True, help="Fresh audit directory, or its parent")
    parser.add_argument("--orbit", type=Path, required=True, help="Lean 4.33 replay evidence root")
    parser.add_argument("--grid", type=Path, required=True, help="Isolated grid replay preparation root")
    parser.add_argument("--grid-log", type=Path, required=True, help="Selected terminal grid log directory")
    parser.add_argument("--regression", type=Path, required=True, help="Lightweight replay regression output")
    reconciler = Reconciler(parser.parse_args())
    reconciler.audit()
    reconciler.shared()
    reconciler.orbit()
    reconciler.grid()
    print(json.dumps(reconciler.finish(), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
