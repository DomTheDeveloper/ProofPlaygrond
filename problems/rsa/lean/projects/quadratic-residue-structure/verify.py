#!/usr/bin/env python3
"""Build this project and audit every explicit public named declaration.

Run with Lean 4.35.0 on PATH and Python 3.11 or newer. Only the aggregate
QuadraticResidueStructure target is built. The restricted source inventory
fails on unsupported declaration syntax; Lean compilation and the kernel
axiom audit supply the proof checks. Audit.lean and receipts are regenerated.
Bounded checks concern finite modular mathematics, not timing or factor recovery.
"""

from __future__ import annotations

from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tomllib


HERE = Path(__file__).resolve().parent
RECEIPTS = HERE / "receipts"
MODULES = (
    "PrimeField", "TranslationStabilizer", "CRTCount", "SquarefreePeriod",
    "OracleCount", "IntervalCounts", "IncompleteSums", "DivisorBoundary",
    "CharacterApproximation", "CertifiedDivisorDecision", "IntervalDecisionCost",
    "QuotientPlateaus", "HarmonicBoundary", "AffineBlockCertificate", "AffineBlockSize",
    "ImplicitAffineFamily", "ImplicitFamilyRigidity", "ImplicitCoverageCount", "ImplicitGroupWidth",
    "VaryingAffineFamily", "BilinearRectangle", "BilinearBudget",
    "QuadraticResidueStructure",
)
TARGET = "QuadraticResidueStructure"
NAMESPACE = "QuadraticResidueStructure"
LEAN_PIN = "leanprover/lean4:v4.35.0"
MATHLIB_PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
KINDS = "theorem|lemma|def|abbrev|opaque|structure|inductive|class|instance"
MODIFIERS = "public|private|protected|noncomputable|nonrec"
NAME = r"[A-Za-z_][A-Za-z_0-9']*"
DECLARATION = re.compile(
    rf"^[ \t]*(?P<modifiers>(?:(?:{MODIFIERS})[ \t]+)*)"
    rf"(?P<kind>{KINDS})[ \t]+(?P<name>{NAME})(?=[ \t\n:({{\[])",
    re.MULTILINE,
)
DECLARATION_TOKEN = re.compile(rf"\b(?:{KINDS})\b")
SCOPE_START = re.compile(
    r"^[ \t]*(?:(?:public|private|noncomputable)[ \t]+)*"
    r"(?:namespace|section|end)\b", re.MULTILINE,
)
SCOPE = re.compile(
    r"^[ \t]*(?P<modifiers>(?:(?:public|private|noncomputable)[ \t]+)*)"
    rf"(?P<kind>namespace|section|end)(?:[ \t]+(?P<name>{NAME}(?:\.{NAME})*))?"
    r"[ \t]*$", re.MULTILINE,
)
IMPORT = re.compile(
    rf"^[ \t]*(?:public[ \t]+)?import[ \t]+({NAME}(?:\.{NAME})*)[ \t]*$",
    re.MULTILINE,
)
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|trustCompiler)\b"
    r"|\bLean\.(?:ofReduce|ofReduceBool|mkSorry)\b"
)
UNSUPPORTED_COMMAND = re.compile(
    r"^[ \t]*(?:(?:public|private|local|scoped)[ \t]+)*"
    r"(?:constant|mutual|alias|export|macro|macro_rules|syntax|elab|elab_rules|"
    r"initialize|builtin_initialize|declare_syntax_cat)\b", re.MULTILINE,
)
AXIOM_RECORD = re.compile(
    r"^'(?P<name>[^']+)' (?:depends on axioms:\s*\[(?P<axioms>[^\]]*)\]"
    r"|does not depend on any axioms)[ \t]*$", re.MULTILINE,
)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def code_only(source: str) -> str:
    """Mask nested comments and quoted strings, preserving positions/newlines."""
    output = list(source)
    i, depth, quoted = 0, 0, False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                output[i:i + 2] = "  "
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                output[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if source[i] != "\n":
                    output[i] = " "
                i += 1
        elif quoted:
            if source[i] == "\\":
                output[i] = " "
                if i + 1 < len(source) and source[i + 1] != "\n":
                    output[i + 1] = " "
                i += 2
            else:
                quoted = source[i] != '"'
                if source[i] != "\n":
                    output[i] = " "
                i += 1
        elif source.startswith("/-", i):
            output[i:i + 2] = "  "
            depth = 1
            i += 2
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                output[i] = " "
                i += 1
        elif source[i] == '"':
            output[i] = " "
            quoted = True
            i += 1
        else:
            i += 1
    if depth or quoted:
        raise RuntimeError("Unclosed comment or string in source inventory")
    return "".join(output)


def mask_attributes(code: str) -> str:
    """Support standalone, same-line, and multiline declaration attributes."""
    output = list(code)
    i = 0
    while i < len(code):
        if not code.startswith("@[", i):
            i += 1
            continue
        depth, start = 1, i
        i += 2
        while i < len(code) and depth:
            depth += (code[i] == "[") - (code[i] == "]")
            i += 1
        if depth:
            raise RuntimeError("Unclosed attribute in source inventory")
        for j in range(start, i):
            if code[j] != "\n":
                output[j] = " "
    return "".join(output)


def inventory(module: str) -> tuple[list[dict], list[dict], list[str]]:
    path = HERE / f"{module}.lean"
    source = path.read_text(encoding="utf-8")
    code = code_only(source)
    if hit := FORBIDDEN.search(code):
        raise RuntimeError(f"Forbidden proof token {hit.group()!r} in {path.name}")
    headers = mask_attributes(code)
    if next((line.strip() for line in headers.splitlines() if line.strip()), "") != "module":
        raise RuntimeError(f"Expected a module-system source: {path.name}")
    if hit := UNSUPPORTED_COMMAND.search(headers):
        raise RuntimeError(f"Inventory needs support for {hit.group().strip()!r} in {path.name}")
    declarations = list(DECLARATION.finditer(headers))
    # Do not silently skip anonymous instances, unusual names, or unsupported
    # modifiers: every declaration keyword must occur in a recognized header.
    matched = {match.start("kind") for match in declarations}
    tokens = {match.start() for match in DECLARATION_TOKEN.finditer(headers)}
    if tokens != matched:
        lines = [source.count("\n", 0, position) + 1 for position in sorted(tokens ^ matched)]
        raise RuntimeError(f"Unrecognized declaration syntax in {path.name}, lines {lines}")
    scopes = list(SCOPE.finditer(headers))
    if {match.start() for match in SCOPE_START.finditer(headers)} != {match.start() for match in scopes}:
        raise RuntimeError(f"Unrecognized namespace/section syntax in {path.name}")
    public, private, stack = [], [], []
    events = sorted([(m.start(), "scope", m) for m in scopes]
                    + [(m.start(), "declaration", m) for m in declarations], key=lambda event: event[0])
    for _, event, match in events:
        modifiers = match.group("modifiers").split()
        if len(modifiers) != len(set(modifiers)) or {"public", "private"} <= set(modifiers):
            raise RuntimeError(f"Ambiguous visibility in {path.name}")
        kind, name = match.group("kind", "name")
        visibility = stack[-1]["public"] if stack else False
        if "public" in modifiers:
            visibility = True
        elif "private" in modifiers:
            visibility = False
        if event == "scope":
            if kind == "end":
                if modifiers or not stack or (name and name != stack[-1]["name"]):
                    raise RuntimeError(f"Unmatched scope end {name!r} in {path.name}")
                stack.pop()
            else:
                if kind == "namespace" and (not name or modifiers):
                    raise RuntimeError(f"Unsupported namespace header in {path.name}")
                stack.append({"kind": kind, "name": name, "public": visibility})
            continue
        namespace = ".".join(frame["name"] for frame in stack if frame["kind"] == "namespace")
        if namespace != NAMESPACE and not namespace.startswith(NAMESPACE + "."):
            raise RuntimeError(f"Declaration {name} lies outside {NAMESPACE} in {path.name}")
        record = {"module": module, "kind": kind, "source_name": name,
                  "file": path.name, "line": source.count("\n", 0, match.start("kind")) + 1}
        if visibility:
            record["name"] = f"{namespace}.{name}"
            public.append(record)
        else:
            record["qualified_source_name"] = f"{namespace}.{name}"
            record["visibility"] = "explicit private" if "private" in modifiers else "module private"
            private.append(record)
    if any(frame["kind"] == "namespace" or frame["name"] for frame in stack):
        raise RuntimeError(f"Unclosed named scope in {path.name}")
    if not public:
        raise RuntimeError(f"No public declarations inventoried in {path.name}")
    return public, private, IMPORT.findall(headers)


def run(command: list[str], receipt: str) -> str:
    environment = os.environ.copy()
    environment.setdefault("LEAN_NUM_THREADS", "2")
    result = subprocess.run(command, cwd=HERE, env=environment, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (RECEIPTS / receipt).write_text("$ " + shlex.join(command) + "\n" + result.stdout,
                                   encoding="utf-8")
    if result.returncode:
        sys.stdout.write(result.stdout)
        raise RuntimeError(f"Command failed with status {result.returncode}: {shlex.join(command)}")
    return result.stdout


def audit_output(output: str, expected_names: set[str]) -> tuple[set[str], dict[str, list[str]]]:
    if re.search(r"\b(?:warning|error):", output):
        raise RuntimeError("Axiom audit emitted a warning or error")
    matches = list(AXIOM_RECORD.finditer(output))
    names = [match.group("name") for match in matches]
    if len(names) != len(set(names)) or set(names) != expected_names:
        raise RuntimeError(f"Audit inventory mismatch: {sorted(expected_names ^ set(names))}; duplicate records also rejected")
    if AXIOM_RECORD.sub("", output).strip():
        raise RuntimeError("Unrecognized output in axiom audit transcript")
    dependencies = {
        match.group("name"): sorted({name.strip() for name in (match.group("axioms") or "").split(",")
                                     if name.strip()})
        for match in matches
    }
    used = {axiom for values in dependencies.values() for axiom in values}
    if not used <= ALLOWED_AXIOMS:
        raise RuntimeError(f"Unexpected axiom dependencies: {sorted(used - ALLOWED_AXIOMS)}")
    return used, dependencies


def verify() -> dict:
    if not __debug__:
        raise RuntimeError("Run this verifier without Python -O")
    source_paths = [HERE / f"{module}.lean" for module in MODULES]
    source_paths += [HERE / name for name in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py", "bounded_checks.py",
        "interval_checks.py", "decision_checks.py", "evaluator_checks.py", "implicit_checks.py", "varying_checks.py",
    )]
    hashes = {path.name: sha256(path) for path in source_paths}
    if (HERE / "lean-toolchain").read_text().strip() != LEAN_PIN:
        raise RuntimeError(f"Expected lean-toolchain pin {LEAN_PIN}")
    config = tomllib.loads((HERE / "lakefile.toml").read_text())
    requirements = [item for item in config.get("require", []) if item.get("name") == "mathlib"]
    if len(requirements) != 1 or requirements[0].get("rev") != MATHLIB_PIN:
        raise RuntimeError("lakefile.toml does not pin the expected Mathlib revision")
    libraries = [item for item in config.get("lean_lib", []) if item.get("name") == TARGET]
    if len(libraries) != 1 or set(libraries[0].get("roots", [])) != set(MODULES):
        raise RuntimeError("Configured library roots differ from the audited module inventory")
    manifest = json.loads((HERE / "lake-manifest.json").read_text())
    packages = [item for item in manifest.get("packages", []) if item.get("name") == "mathlib"]
    if len(packages) != 1 or packages[0].get("rev") != MATHLIB_PIN:
        raise RuntimeError("lake-manifest.json does not resolve the expected Mathlib revision")
    mathlib = (HERE / manifest["packagesDir"] / "mathlib").resolve(strict=True)
    revision = run(["git", "-C", str(mathlib), "rev-parse", "HEAD"], "mathlib-revision.txt").strip()
    if revision != MATHLIB_PIN:
        raise RuntimeError(f"Materialized Mathlib revision differs: {revision}")
    dirty = run(["git", "-C", str(mathlib), "status", "--porcelain", "--untracked-files=no"],
                "mathlib-status.txt").strip()
    if dirty:
        raise RuntimeError("Materialized Mathlib contains tracked modifications")
    if (mathlib / "lean-toolchain").read_text().strip() != LEAN_PIN:
        raise RuntimeError("Materialized Mathlib uses a different Lean toolchain pin")
    version = run(["lake", "env", "lean", "--version"], "toolchain.txt").strip()
    if not version.startswith("Lean (version 4.35.0,"):
        raise RuntimeError(f"Expected Lean 4.35.0; got {version}")
    records, private_records, imports = [], [], {}
    for module in MODULES:
        public, private, imported = inventory(module)
        records.extend(public)
        private_records.extend(private)
        imports[module] = imported
    names = {record["name"] for record in records}
    if len(names) != len(records):
        raise RuntimeError("Duplicate public declaration names across modules")
    reachable, pending = set(), [TARGET]
    while pending:
        module = pending.pop()
        if module not in reachable:
            reachable.add(module)
            pending.extend(name for name in imports[module] if name in MODULES)
    if reachable != set(MODULES):
        raise RuntimeError(f"Target omits inventoried modules: {sorted(set(MODULES) - reachable)}")
    audit_text = "module\n\npublic import QuadraticResidueStructure\n\n"
    audit_text += "/- Generated by verify.py: every explicit public named source declaration.\n"
    audit_text += "Referenced private helpers are included transitively in these axiom audits. -/\n"
    audit_text += "".join(f"#print axioms {record['name']}\n" for record in records)
    (HERE / "Audit.lean").write_text(audit_text, encoding="utf-8")
    if re.findall(r"^#print axioms (.+)$", audit_text, re.MULTILINE) != [record["name"] for record in records]:
        raise RuntimeError("Generated Audit.lean differs from the validated inventory")
    hashes["Audit.lean"] = sha256(HERE / "Audit.lean")
    build = run(["lake", "--wfail", "build", TARGET], "build.txt")
    if re.search(r"\b(?:warning|error):", build):
        raise RuntimeError("Target build emitted a warning or error")
    output = run(["lake", "env", "lean", "Audit.lean"], "axioms.txt")
    used, dependencies = audit_output(output, names)
    run([sys.executable, "bounded_checks.py"], "bounded-run.txt")
    bounded = json.loads((RECEIPTS / "bounded-checks.json").read_text())
    if bounded.get("status") != "passed":
        raise RuntimeError("Independent bounded checks did not pass")
    if bounded.get("checker_source") != "bounded_checks.py" or bounded.get("checker_sha256") != hashes["bounded_checks.py"]:
        raise RuntimeError("Bounded-check receipt does not match the executed source")
    run([sys.executable, "interval_checks.py"], "interval-output.txt")
    interval = json.loads((RECEIPTS / "interval-checks.json").read_text())
    if interval.get("status") != "passed":
        raise RuntimeError("Independent interval checks did not pass")
    if interval.get("checker_source") != "interval_checks.py" or interval.get("checker_sha256") != hashes["interval_checks.py"]:
        raise RuntimeError("Interval-check receipt does not match the executed source")
    run([sys.executable, "decision_checks.py"], "decision-output.txt")
    decision = json.loads((RECEIPTS / "decision-checks.json").read_text())
    if decision.get("status") != "passed":
        raise RuntimeError("Independent decision-precision checks did not pass")
    if decision.get("checker_source") != "decision_checks.py" or decision.get("checker_sha256") != hashes["decision_checks.py"]:
        raise RuntimeError("Decision-check receipt does not match the executed source")
    run([sys.executable, "evaluator_checks.py"], "evaluator-output.txt")
    evaluator = json.loads((RECEIPTS / "evaluator-checks.json").read_text())
    if evaluator.get("status") != "passed":
        raise RuntimeError("Independent evaluator-certificate checks did not pass")
    if evaluator.get("checker_source") != "evaluator_checks.py" or evaluator.get("checker_sha256") != hashes["evaluator_checks.py"]:
        raise RuntimeError("Evaluator-check receipt does not match the executed source")
    run([sys.executable, "implicit_checks.py"], "implicit-output.txt")
    implicit = json.loads((RECEIPTS / "implicit-checks.json").read_text())
    if implicit.get("status") != "passed":
        raise RuntimeError("Independent implicit-family checks did not pass")
    if implicit.get("checker_source") != "implicit_checks.py" or implicit.get("checker_sha256") != hashes["implicit_checks.py"]:
        raise RuntimeError("Implicit-check receipt does not match the executed source")
    run([sys.executable, "varying_checks.py", "--output", "receipts/varying-checks.json"], "varying-output.txt")
    varying = json.loads((RECEIPTS / "varying-checks.json").read_text())
    if varying.get("status") != "passed":
        raise RuntimeError("Independent varying-family checks did not pass")
    if varying.get("checker_source") != "varying_checks.py" or varying.get("checker_sha256") != hashes["varying_checks.py"]:
        raise RuntimeError("Varying-check receipt does not match the executed source")
    for module in ("AffineBlockCertificate", "VaryingAffineFamily", "BilinearRectangle", "BilinearBudget"):
        relative = f"{module}.lean"
        if varying.get("lean_source_sha256", {}).get(relative) != hashes[relative]:
            raise RuntimeError(f"Varying-check receipt does not match {relative}")
    for relative, expected in hashes.items():
        if sha256(HERE / relative) != expected:
            raise RuntimeError(f"Source changed during verification: {relative}")
    transcript_names = (
        "toolchain.txt", "mathlib-revision.txt", "mathlib-status.txt", "build.txt",
        "axioms.txt", "bounded-run.txt", "bounded-output.txt", "interval-output.txt", "decision-output.txt",
        "evaluator-output.txt", "implicit-output.txt", "varying-output.txt",
    )
    receipt_hashes = {f"receipts/{name}": sha256(RECEIPTS / name)
                      for name in (*transcript_names, "bounded-checks.json", "interval-checks.json", "decision-checks.json",
                                   "evaluator-checks.json", "implicit-checks.json", "varying-checks.json")}
    breakdown = {}
    for module in MODULES:
        kinds = Counter(record["kind"] for record in records if record["module"] == module)
        private_kinds = Counter(record["kind"] for record in private_records if record["module"] == module)
        breakdown[module] = {
            "public_theorem_count": kinds["theorem"] + kinds["lemma"],
            "public_named_declaration_count": sum(kinds.values()),
            "public_declarations_by_kind": dict(sorted(kinds.items())),
            "private_helper_count": sum(private_kinds.values()),
            "private_helpers_by_kind": dict(sorted(private_kinds.items())),
        }
    return {
        "status": "passed", "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "lean_version": version, "lean_toolchain_pin": LEAN_PIN,
        "mathlib_revision": revision, "mathlib_materialized_path": str(mathlib),
        "mathlib_tracked_worktree_clean": True,
        "project_dependencies": ["Lean standard library", f"Mathlib {MATHLIB_PIN}"],
        "module_count": len(MODULES), "modules": list(MODULES),
        "public_theorem_count": sum(record["kind"] in {"theorem", "lemma"} for record in records),
        "public_named_declaration_count": len(records), "module_breakdown": breakdown,
        "declaration_count_scope": "Explicit public named source declarations; generated auxiliaries, constructors, projections and imported declarations are not separately counted.",
        "private_helper_count": len(private_records), "private_helpers": private_records,
        "private_helper_audit": "All helpers are inventoried and source-scanned and their proofs are checked by the build. Referenced helpers occur transitively in public axiom audits; no separate audit of unused private helpers is claimed.",
        "allowed_axioms": sorted(ALLOWED_AXIOMS), "axioms_used": sorted(used),
        "axioms_by_declaration": dependencies,
        "source_token_scan": "passed; comments/strings masked, supplementary to Lean compilation and axiom audit",
        "inventory_validation": "passed; every explicit declaration keyword recognized, namespace and visibility scopes checked, names unique, all modules imported by the target",
        "bounded_checks": {"status": "passed", "receipt": "receipts/bounded-checks.json",
                           "checker_sha256": bounded["checker_sha256"], "totals": bounded.get("totals"),
                           "scope": "Independent finite consistency checks; not a universal proof, timing model, or factoring benchmark."},
        "interval_checks": {"status": "passed", "receipt": "receipts/interval-checks.json",
                            "checker_sha256": interval["checker_sha256"],
                            "boolean_blocks": interval.get("boolean_blocks"),
                            "incomplete_characters": interval.get("incomplete_characters"),
                            "scope": "Independent finite checks of periodic intervals, Boolean count bounds, bit flips, and incomplete character identities; not a universal query lower-bound proof or a runtime benchmark."},
        "build_target": TARGET, "repository_wide_build": False,
        "decision_checks": {"status": "passed", "receipt": "receipts/decision-checks.json",
                            "checker_sha256": decision["checker_sha256"],
                            "checks": decision["checks"], "counts": decision["counts"],
                            "scope": "Bounded exact arithmetic checks of divisor boundaries, decision precision, and explicit counterexamples; not an evaluator or recovery benchmark."},
        "evaluator_checks": {"status": "passed", "receipt": "receipts/evaluator-checks.json",
                             "checker_sha256": evaluator["checker_sha256"],
                             "checks": evaluator["checks"], "counts": evaluator["counts"],
                             "scope": "Fixed exact checks of quotient groups, harmonic error, and finite block certificates; no cover algorithm or runtime result."},
        "implicit_checks": {"status": "passed", "receipt": "receipts/implicit-checks.json",
                            "checker_sha256": implicit["checker_sha256"],
                            "checks": implicit["explicit_checks_total"],
                            "counts": implicit["explicit_checks_by_label"],
                            "scope": "Fixed exact checks of implicit endpoint families, distinct image counts, clipped lattice counts and geometric restrictions; no complete cover or factoring-cost result."},
        "varying_checks": {"status": "passed", "receipt": "receipts/varying-checks.json",
                           "checker_sha256": varying["checker_sha256"],
                           "checks": varying["explicit_checks_total"],
                           "counts": varying["explicit_checks_by_label"],
                           "scope": "Fixed exact checks of quartic certificates, bilinear block products with multiplicity, natural size budgets and divisor/support distinctions; no fast evaluator or factoring benchmark."},
        "source_sha256": hashes, "receipt_sha256": receipt_hashes,
        "transcripts": [f"receipts/{name}" for name in transcript_names],
        "declarations": records,
    }


def main() -> None:
    RECEIPTS.mkdir(exist_ok=True)
    destination = RECEIPTS / "verification.json"
    started = datetime.now(timezone.utc).isoformat()
    destination.write_text(json.dumps({"status": "running", "started_at_utc": started}, indent=2) + "\n")
    try:
        summary = verify()
    except Exception as error:
        destination.write_text(json.dumps({
            "status": "failed", "started_at_utc": started,
            "failed_at_utc": datetime.now(timezone.utc).isoformat(), "error": str(error),
            "note": "Other receipts may be partial or from an earlier run; this execution did not verify the package.",
        }, indent=2) + "\n")
        raise
    destination.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"PASS: {summary['module_count']} modules, {summary['public_theorem_count']} public theorems, "
          f"{summary['public_named_declaration_count']} public named declarations audited.")
    print(f"PASS: {summary['private_helper_count']} private helpers inventoried; permitted axioms only.")
    print(f"PASS: Lean 4.35.0 and materialized Mathlib {MATHLIB_PIN}; bounded, interval, decision, evaluator, implicit and varying checks passed.")


if __name__ == "__main__":
    main()
