#!/usr/bin/env python3
"""Build and audit bounded recovery, using only Python's standard library.

Run from any directory:
  python3 verify_bounded_recovery.py --lake /path/to/toolchain/bin/lake

Commands run without a shell. Receipts are issued only after all checks pass.
The JSON receipt is written last and hashes its three accompanying logs.
"""

from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
PORTED_MODULE = "RSA/BoundedRecovery/Certificates.lean"
REQUIRED_MAIN_THEOREMS = frozenset({
    "RSA.bounded_recovery_exact", "RSA.bounded_recovery_square_test_bound",
    "RSA.bounded_recovery_factor_gap_limit", "RSA.bounded_recovery_cost_envelopes",
})
LIMITS = [
    "Lean checks the stated theorems and logical dependencies under the recorded "
    "toolchain. The hypotheses remain part of every claim.",
    "Finite Lean traversals are mathematical reference specifications. No "
    "correspondence theorem with the Python implementation is asserted.",
    "Complexity envelopes use the declared arithmetic work models and counted "
    "operations. They are not operational runtime bounds for the Lean reference "
    "traversals or Python implementations.",
    "Hardware timings and historical benchmarks are evidence, not Lean proofs "
    "of performance or universal speed superiority.",
    "Wheel square-test domination is non-strict in general: equal counts can "
    "occur. A reduction in counted tests is not a wall-clock guarantee.",
    "A fixed finite wheel retains a positive density and factor-gap lower bounds "
    "remain. No polynomial-time factoring claim is certified.",
    "Historical priority and prior-work attribution require the paper's external "
    "references; this proof audit does not establish them.",
]


class VerificationError(Exception):
    """A failed verification condition."""


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def lean_code(source: str, label: str) -> str:
    """Mask nested comments and strings while preserving offsets and newlines."""
    out = list(source)
    size = len(source)
    i = 0

    def mask(start: int, stop: int) -> None:
        for j in range(start, stop):
            if out[j] not in "\r\n":
                out[j] = " "

    while i < size:
        start = i
        if source.startswith("--", i):
            end = source.find("\n", i)
            i = size if end < 0 else end
            mask(start, i)
        elif source.startswith("/-", i):
            depth = 1
            i += 2
            while i < size and depth:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise VerificationError(f"{label}: unterminated block comment")
            mask(start, i)
        elif source[i] == "«":
            end = source.find("»", i + 1)
            if end < 0:
                raise VerificationError(f"{label}: unterminated quoted identifier")
            i = end + 1
        elif source[i] == "r" and (raw := re.match(r'r(#+)"', source[i:])):
            closing = '"' + raw.group(1)
            end = source.find(closing, i + raw.end())
            if end < 0:
                raise VerificationError(f"{label}: unterminated raw string")
            i = end + len(closing)
            mask(start, i)
        elif source[i] == '"':
            i += 1
            while i < size:
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            else:
                raise VerificationError(f"{label}: unterminated string")
            mask(start, min(i, size))
        else:
            i += 1
    return "".join(out)


def mask_attributes(code: str, label: str) -> str:
    """Permit attributes on the same line as a declaration or several lines."""
    result = list(code)
    i = 0
    while i < len(code):
        if not code.startswith("@[", i):
            i += 1
            continue
        start = i
        i += 2
        depth = 1
        while i < len(code) and depth:
            if code[i] == "[":
                depth += 1
            elif code[i] == "]":
                depth -= 1
            i += 1
        if depth:
            raise VerificationError(f"{label}: unterminated declaration attribute")
        for j in range(start, i):
            if result[j] not in "\r\n":
                result[j] = " "
    return "".join(result)


NAME_PART = r"(?:«[^»\r\n]+»|[^\W\d][\w']*)"
LEAN_NAME = rf"{NAME_PART}(?:\.{NAME_PART})*"
COMMAND = re.compile(
    rf"^[ \t]*(?:"
    rf"(?P<scope>namespace|section)[ \t]*(?P<scope_name>{LEAN_NAME})?[ \t]*$|"
    rf"noncomputable[ \t]+(?P<nc_section>section)[ \t]*(?P<nc_name>{LEAN_NAME})?[ \t]*$|"
    rf"(?P<end>end)(?:[ \t]+(?P<end_name>{LEAN_NAME}))?[ \t]*$|"
    rf"(?P<modifiers>(?:(?:private|protected|noncomputable|public|nonrec)\s+)*)"
    rf"(?P<kind>theorem|lemma)\s+(?P<decl_name>{LEAN_NAME})(?=\s|[:(\{{\[])|"
    rf"#print[ \t]+axioms[ \t]+(?P<print_name>{LEAN_NAME})[ \t]*$"
    rf")", re.MULTILINE,
)


def source_inventory(code: str, label: str) -> tuple[list[str], list[str]]:
    """Inventory explicit public declarations; fail on unrecognized headers.

    This is a source inventory, not a replacement for Lean elaboration. Private
    theorems are omitted; their dependencies are still checked transitively.
    """
    code = mask_attributes(code, label)
    namespace = ""
    frames: list[tuple[str, str, str]] = []
    declarations: list[str] = []
    prints: list[str] = []
    recognized: set[int] = set()

    def qualify(name: str) -> str:
        if name.startswith("_root_."):
            return name[len("_root_."):]
        return f"{namespace}.{name}" if namespace else name

    for match in COMMAND.finditer(code):
        scope = match.group("scope") or match.group("nc_section")
        if scope:
            name = match.group("scope_name") or match.group("nc_name") or ""
            if scope == "namespace" and not name:
                raise VerificationError(f"{label}: unnamed namespace")
            recognized.add(match.start("scope") if match.group("scope")
                           else match.start("nc_section"))
            frames.append((scope, name, namespace))
            if scope == "namespace":
                namespace = qualify(name)
        elif match.group("end"):
            if not frames:
                raise VerificationError(f"{label}: unmatched end command")
            kind, name, previous = frames.pop()
            ending = match.group("end_name")
            valid_names = {name, namespace} if kind == "namespace" else {name}
            if ending and ending not in valid_names:
                raise VerificationError(f"{label}: end {ending} does not close {kind} {name}")
            namespace = previous
        elif match.group("kind"):
            recognized.add(match.start("kind"))
            if "private" not in match.group("modifiers").split():
                declarations.append(qualify(match.group("decl_name")))
        elif match.group("print_name"):
            prints.append(qualify(match.group("print_name")))
    if frames:
        raise VerificationError(f"{label}: unclosed namespace or section")
    for match in re.finditer(r"\b(?:namespace|section|theorem|lemma)\b", code):
        if match.start() not in recognized:
            line = code.count("\n", 0, match.start()) + 1
            raise VerificationError(f"{label}:{line}: unsupported declaration/scope syntax")
    return declarations, prints


SOURCE_FORBIDDEN = [
    (r"\b(?:sorry|admit|sorryAx|native_decide)\b", "proof hole or native proof shortcut"),
    (r"\bunsafe\b", "unsafe declaration"),
    (r"(?m)^\s*(?:(?:private|protected|public)\s+)*axiom\b", "new axiom declaration"),
    (r"\b(?:Lean\.)?ofReduceBool\b", "native reduction trust escape"),
    (r"\bdebug\.skipKernelTC\b", "kernel-check bypass option"),
    (r"@\[[^\]]*\b(?:implemented_by|extern)\b", "external implementation attribute"),
]


def check_source(code: str, label: str) -> None:
    for pattern, description in SOURCE_FORBIDDEN:
        match = re.search(pattern, code)
        if match:
            line = code.count("\n", 0, match.start()) + 1
            raise VerificationError(f"{label}:{line}: forbidden {description}")


AXIOM_REPORT = re.compile(
    r"^'(?P<name>[^\r\n]+)'[ \t]+(?:"
    r"depends on axioms:\s*\[(?P<axioms>[^\]]*)\]|"
    r"does not depend on any axioms)[ \t]*\.?[ \t]*$", re.MULTILINE,
)


def parse_axioms(output: str, label: str) -> dict[str, list[str]]:
    # Lake replays Lean messages with source locations; audit runs usually emit
    # the bare report. Keep the original output in the logs and normalize only
    # the parser input. ANSI styling, if enabled externally, is immaterial.
    output = re.sub(r"\x1b\[[0-9;]*m", "", output)
    output = re.sub(r"(?m)^[ \t]*info:[ \t]+[^\r\n]*?:[0-9]+:[0-9]+:[ \t]*(?=')",
                    "", output)
    reports: dict[str, list[str]] = {}
    matched_spans = []
    for match in AXIOM_REPORT.finditer(output):
        name = match.group("name")
        axioms = sorted({a.strip() for a in (match.group("axioms") or "").split(",")
                         if a.strip()})
        unexpected = set(axioms) - ALLOWED_AXIOMS
        if unexpected:
            raise VerificationError(f"{label}: {name} uses unexpected axioms: "
                                    + ", ".join(sorted(unexpected)))
        if name in reports and reports[name] != axioms:
            raise VerificationError(f"{label}: contradictory axiom reports for {name}")
        reports[name] = axioms
        matched_spans.append(match.span())
    for mention in re.finditer(r"depends on axioms:|does not depend on any axioms", output):
        if not any(start <= mention.start() < end for start, end in matched_spans):
            raise VerificationError(f"{label}: unrecognized axiom report format")
    return reports


def source_paths(root: Path) -> list[Path]:
    required = [root / name for name in (
        "RSA.lean", "Audit.lean", "RSA/BoundedRecovery.lean",
        "BoundedRecoveryAudit.lean", "verify_bounded_recovery.py", "lean-toolchain",
        "lakefile.toml",
    )]
    missing = [p.relative_to(root).as_posix() for p in required if not p.is_file()]
    if missing:
        raise VerificationError("Missing required source files: " + ", ".join(missing))
    # Hash all local RSA imports, in addition to the new package and entrypoint.
    paths = set(required) | set((root / "RSA").rglob("*.lean"))
    manifest = root / "lake-manifest.json"
    if manifest.is_file():
        paths.add(manifest)
    return sorted(paths)


def read_sources(root: Path) -> dict[str, bytes]:
    return {p.relative_to(root).as_posix(): p.read_bytes() for p in source_paths(root)}


def hashes(sources: dict[str, bytes]) -> dict[str, str]:
    return {name: sha256(data) for name, data in sorted(sources.items())}


def run_command(argv: list[str], root: Path, env: dict[str, str]) -> dict:
    print("Running " + json.dumps(argv), flush=True)
    result = subprocess.run(argv, cwd=root, env=env, shell=False,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", errors="replace", check=False)
    record = {"argv": argv, "cwd": str(root), "returnCode": result.returncode,
              "output": result.stdout}
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise VerificationError(f"Command failed with status {result.returncode}: "
                                + json.dumps(argv))
    return record


def log_text(records: list[dict]) -> str:
    chunks = []
    for record in records:
        chunks.append("command: " + json.dumps(record["argv"]) + "\n"
                      + "cwd: " + record["cwd"] + "\n"
                      + "returnCode: " + str(record["returnCode"]) + "\n"
                      + record["output"].rstrip() + "\n")
    return "\n".join(chunks)


def atomic_write(path: Path, data: bytes) -> None:
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".bounded-recovery-",
                                         delete=False) as handle:
            temporary = Path(handle.name)
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temporary, path)
    finally:
        if temporary is not None and temporary.exists():
            temporary.unlink()


def verify(lake_argument: str) -> dict:
    root = Path(__file__).resolve().parent
    resolved_lake = shutil.which(lake_argument)
    if resolved_lake is None:
        raise VerificationError("Cannot locate lake; pass --lake /path/to/toolchain/bin/lake")
    # Preserve a Lake shim's basename: resolving an elan symlink would invoke
    # the elan dispatcher under the wrong name.
    lake = str(Path(resolved_lake).absolute())
    env = os.environ.copy()
    env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
    sources = read_sources(root)
    source_hashes = hashes(sources)
    codes = {name: lean_code(data.decode("utf-8"), name)
             for name, data in sources.items() if name.endswith(".lean")}
    for name, code in codes.items():
        check_source(code, name)
    module_names = sorted(name for name in codes if
                          name.startswith("RSA/BoundedRecovery/")
                          or name in {"RSA.lean", "RSA/BoundedRecovery.lean"})
    by_module = {name: source_inventory(codes[name], name)[0] for name in module_names}
    declarations = [name for names in by_module.values() for name in names]
    duplicates = sorted(name for name, count in Counter(declarations).items() if count != 1)
    if duplicates:
        raise VerificationError("Duplicate public theorem names: " + ", ".join(duplicates))
    all_public = sorted(declarations)
    ported = sorted(by_module.get(PORTED_MODULE, []))
    if len(ported) != 21:
        raise VerificationError(f"Expected 21 ported theorems in {PORTED_MODULE}; "
                                f"found {len(ported)}")
    missing_main = REQUIRED_MAIN_THEOREMS - set(by_module["RSA.lean"])
    if missing_main:
        raise VerificationError("Missing main-entrypoint theorems: "
                                + ", ".join(sorted(missing_main)))
    audit_requests = {name: source_inventory(codes[name], name)[1]
                      for name in ("Audit.lean", "BoundedRecoveryAudit.lean")}
    missing_requests = set(all_public) - set(audit_requests["BoundedRecoveryAudit.lean"])
    if missing_requests:
        raise VerificationError("BoundedRecoveryAudit.lean omits public theorems: "
                                + ", ".join(sorted(missing_requests)))
    version = run_command([lake, "env", "lean", "--version"], root, env)
    toolchain = sources["lean-toolchain"].decode("utf-8").strip()
    expected_version = toolchain.rsplit(":", 1)[-1].removeprefix("v")
    version_match = re.search(r"Lean \(version ([^,\s]+)", version["output"])
    if not version_match or version_match.group(1) != expected_version:
        raise VerificationError(f"Lean version disagrees with {toolchain}: "
                                + version["output"].strip())
    build = run_command([lake, "build"], root, env)
    core = run_command([lake, "env", "lean", "Audit.lean"], root, env)
    bounded = run_command([lake, "env", "lean", "BoundedRecoveryAudit.lean"], root, env)
    records = [version, build, core, bounded]
    all_axioms: dict[str, list[str]] = {}
    per_command_axioms = []
    # Inspect every output, including any axiom reports emitted by the build.
    for record in records:
        parsed = parse_axioms(record["output"], " ".join(record["argv"]))
        per_command_axioms.append(parsed)
        for name, axioms in parsed.items():
            if name in all_axioms and all_axioms[name] != axioms:
                raise VerificationError(f"Axiom dependencies changed between commands: {name}")
            all_axioms[name] = axioms
    for filename, parsed in zip(("Audit.lean", "BoundedRecoveryAudit.lean"),
                                per_command_axioms[2:]):
        missing = set(audit_requests[filename]) - set(parsed)
        if missing:
            raise VerificationError(f"{filename}: no axiom output for "
                                    + ", ".join(sorted(missing)))
    missing_reports = set(all_public) - set(per_command_axioms[3])
    if missing_reports:
        raise VerificationError("Public theorems missing from audit output: "
                                + ", ".join(sorted(missing_reports)))
    final_hashes = hashes(read_sources(root))
    if source_hashes != final_hashes:
        changed = sorted(name for name in source_hashes.keys() | final_hashes.keys()
                         if source_hashes.get(name) != final_hashes.get(name))
        raise VerificationError("Sources changed during verification; rerun after edits finish: "
                                + ", ".join(changed))
    logs = {
        "bounded-recovery-build.txt": log_text([version, build]).encode("utf-8"),
        "bounded-recovery-axioms.txt": log_text([bounded]).encode("utf-8"),
        "bounded-recovery-core-axioms.txt": log_text([core]).encode("utf-8"),
    }
    receipt = {
        "schemaVersion": 1,
        "status": "verified",
        "generatedAtUTC": datetime.now(timezone.utc).isoformat().replace("+00:00", "Z"),
        "leanVersion": version["output"].strip(),
        "leanToolchain": toolchain,
        "commands": [{key: value for key, value in record.items() if key != "output"}
                     for record in records],
        "sourceSHA256": source_hashes,
        "logSHA256": {name: sha256(data) for name, data in sorted(logs.items())},
        "sourceSnapshotUnchangedDuringVerification": True,
        "publicTheoremCount": len(all_public),
        "publicTheoremCountsByModule": {name: len(names) for name, names in by_module.items()},
        "publicTheoremsByModule": {name: sorted(names) for name, names in by_module.items()},
        "allPublicTheorems": all_public,
        "mainEntrypointPublicTheorems": sorted(by_module["RSA.lean"]),
        "portedTheoremCount": len(ported),
        "portedTheorems": ported,
        "remainingNewTheoremCount": len(all_public) - len(ported),
        "remainingNewTheorems": sorted(set(all_public) - set(ported)),
        "classification": "The 21 declarations in Certificates.lean are ported "
                          "certificates; remaining declarations are additional "
                          "package theorems and main-entrypoint wrappers.",
        "allowedAxioms": sorted(ALLOWED_AXIOMS),
        "axiomsUsed": sorted({axiom for axioms in all_axioms.values() for axiom in axioms}),
        "axiomSets": dict(sorted(all_axioms.items())),
        "publicTheoremAxiomSets": {name: per_command_axioms[3][name] for name in all_public},
        "auditRequestedNames": {name: sorted(set(names))
                                for name, names in audit_requests.items()},
        "auditReportCounts": {"Audit.lean": len(per_command_axioms[2]),
                              "BoundedRecoveryAudit.lean": len(per_command_axioms[3])},
        "sourceChecks": {
            "comments": "Nested comments and strings are masked before checking code.",
            "inventory": "Namespace-aware explicit public theorem/lemma declarations; "
                         "unrecognized declaration headers fail closed.",
            "escapeChecks": [description for _, description in SOURCE_FORBIDDEN],
            "scope": sorted(codes),
            "auditCoverage": "Every public theorem has a #print axioms request "
                             "and an allowed-dependency report.",
        },
        "limits": LIMITS,
    }
    receipts = root / "receipts"
    receipts.mkdir(parents=True, exist_ok=True)
    for name, data in logs.items():
        atomic_write(receipts / name, data)
    atomic_write(receipts / "bounded-recovery.json",
                 (json.dumps(receipt, indent=2, ensure_ascii=False, sort_keys=True)
                  + "\n").encode("utf-8"))
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lake", default="lake", help="Lake executable (default: lake on PATH)")
    args = parser.parse_args()
    try:
        receipt = verify(args.lake)
    except (VerificationError, OSError, UnicodeError) as exc:
        print(f"Verification failed: {exc}", file=sys.stderr)
        print("No new receipts were issued; existing receipts, if any, describe "
              "their earlier source snapshot.", file=sys.stderr)
        return 1
    print(f"Verified {receipt['publicTheoremCount']} public theorems "
          f"({receipt['portedTheoremCount']} ported, "
          f"{receipt['remainingNewTheoremCount']} additional).")
    print("Receipts written to " + str(Path(__file__).resolve().parent / "receipts"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
