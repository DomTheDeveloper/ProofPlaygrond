#!/usr/bin/env python3
"""Inventory all RSA Lean sources at a pinned Git revision; this is not a build."""

from pathlib import Path
import argparse
import collections
import hashlib
import importlib.util
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PREFIX = "problems/rsa/lean/"


def git(*arguments):
    return subprocess.check_output(["git", *arguments], cwd=REPO, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", required=True, help="Commit or revision to inspect")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    revision = git("rev-parse", args.ref + "^{commit}").strip()
    entries = git("ls-tree", "-r", revision, "--", PREFIX).splitlines()
    modes = {row.split("\t", 1)[1]: row.split(" ", 1)[0] for row in entries}
    paths = list(modes)
    source_paths = [p for p in paths if p.endswith(".lean")]
    metadata_paths = [p for p in paths if p.endswith("/lean-toolchain")]
    metadata_paths.append(PREFIX + "projects.json")
    requested = sorted(set(source_paths + metadata_paths))
    query = "".join(revision + ":" + path + "\n" for path in requested).encode()
    raw = subprocess.run(["git", "cat-file", "--batch"], cwd=REPO, input=query,
                         stdout=subprocess.PIPE, check=True).stdout
    blobs, position = {}, 0
    for path in requested:
        end = raw.index(b"\n", position)
        _, kind, size = raw[position:end].split()
        if kind != b"blob":
            raise RuntimeError(f"Not a Git blob: {path}")
        size = int(size)
        blobs[path] = raw[end + 1:end + 1 + size]
        position = end + size + 2
    if position != len(raw):
        raise RuntimeError("Unexpected trailing Git batch output")
    profiles = {item["name"]: item["version"] for item in
                json.loads(blobs[PREFIX + "projects.json"])}
    scanner_path = HERE / "source_scan.py"
    spec = importlib.util.spec_from_file_location("lean_comment_scanner", scanner_path)
    scanner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scanner)
    forbidden = re.compile(
        r"\b(?:sorry|admit|axiom|unsafe|native_decide|bv_decide|sorryAx|"
        r"Lean\.trustCompiler|Lean\.ofReduce(?:Bool)?)\b")
    declaration = re.compile(
        r"(?m)^[ \t]*(?:@\[[^\n]*\][ \t]*)?"
        r"(?:(private|protected|public|noncomputable)\s+)*"
        r"(theorem|lemma|def|abbrev|opaque|constant)\s+([^\s(:\[{]+)")
    files, findings = [], []
    for path in source_paths:
        data = blobs[path]
        text = data.decode()
        is_link = modes[path] == "120000"
        clean = "" if is_link else scanner.clean_source(text)
        relative = Path(path).relative_to(PREFIX)
        group = ("/".join(relative.parts[:2]) if relative.parts[0] == "projects"
                 else "shared" if len(relative.parts) == 1 or relative.parts[0] == "RSA"
                 else relative.parts[0])
        toolchain, basis = None, None
        parent = Path(path).parent
        while str(parent).startswith(PREFIX.rstrip("/")):
            candidate = str(parent / "lean-toolchain")
            if candidate in blobs:
                toolchain = blobs[candidate].decode().strip()
                basis = candidate
                break
            if group.startswith("projects/") and parent == Path(PREFIX) / "projects" / relative.parts[1]:
                if relative.parts[1] in profiles:
                    toolchain = "leanprover/lean4:" + profiles[relative.parts[1]]
                    basis = "projects.json replay profile"
                    break
            parent = parent.parent
        declarations = [{"kind": match[2], "name": match[3],
                         "private": match[1] == "private",
                         "line": clean[:match.start()].count("\n") + 1}
                        for match in declaration.finditer(clean)]
        rejected = [{"token": match[0], "line": clean[:match.start()].count("\n") + 1}
                    for match in forbidden.finditer(clean)]
        findings.extend({"file": path, **item} for item in rejected)
        files.append({"path": path, "group": group,
                      "git_mode": modes[path],
                      "kind": "symlink" if is_link else "source",
                      **({"symlink_target": text} if is_link else {}),
                      "sha256": hashlib.sha256(data).hexdigest(),
                      "toolchain": toolchain, "toolchain_basis": basis,
                      "declarations": declarations, "findings": rejected,
                      "audit_commands": len(re.findall(r"#print\s+axioms\b", clean))})
    counts = collections.Counter(d["kind"] for f in files for d in f["declarations"])
    public = sum(d["kind"] in {"theorem", "lemma"} and not d["private"]
                 for f in files for d in f["declarations"])
    summary = {"commit": revision, "tracked_lean_paths": len(files),
               "regular_lean_files": sum(f["kind"] == "source" for f in files),
               "lean_symlink_paths": sum(f["kind"] == "symlink" for f in files),
               "lexical_declaration_counts": dict(counts),
               "public_theorem_lemma_declarations": public,
               "toolchain_path_counts": dict(collections.Counter(f["toolchain"] for f in files)),
               "forbidden_construct_findings": findings,
               "scope": "Pinned Git source inventory after removing comments and strings; "
                        "historical duplicates are included. Symlinks are inventoried separately "
                        "and their link text is not scanned as Lean source. This is not evidence of compilation.",
               "scanner_sha256": hashlib.sha256(scanner_path.read_bytes()).hexdigest()}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    # One row per source file keeps the generated catalogue reviewable in Git.
    rendered_summary = json.dumps(summary, indent=2).replace("\n", "\n  ")
    rendered_files = ",\n".join("    " + json.dumps(row, separators=(",", ":"))
                                  for row in files)
    args.output.write_text('{\n  "summary": ' + rendered_summary +
                          ',\n  "files": [\n' + rendered_files + '\n  ]\n}\n')
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
