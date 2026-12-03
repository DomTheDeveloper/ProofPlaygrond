"""Replay the recovered proofs using their two Lean releases."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
SHARED = "lean/projects/certified-sieves"
RECOVERED = "lean/sources/recovered/december-02"
OLD = "4.19.0"
NEW = "4.35.0"
GROUPS = ("sieve-cost", "sieve-examples", "recovery-certificates")
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)\s*(?:--.*)?$", re.MULTILINE)


@dataclass(frozen=True)
class Source:
    root: Path
    path: Path
    repository_path: str

    @property
    def name(self):
        return ".".join(self.path.with_suffix("").parts)

    def text(self):
        return (self.root / self.path).read_text(encoding="utf-8")

    def imports(self):
        return sorted(set(IMPORT.findall(self.text())))

    def sha256(self):
        return hashlib.sha256((self.root / self.path).read_bytes()).hexdigest()


def source_tree(root, repository_path, pattern):
    result = {}
    for path in sorted(root.glob(pattern)):
        relative = path.relative_to(root)
        source = Source(root, relative, repository_path + "/" + relative.as_posix())
        result[source.name] = source
    return result


def groups(shared):
    current = source_tree(HERE, RECOVERED, "*.lean")
    catalog = source_tree(shared, SHARED, "Sieve/**/*.lean")
    catalog.update(source_tree(shared, SHARED, "Sieve.lean"))
    historical = {}
    for group in GROUPS:
        subset = source_tree(HERE / group, RECOVERED + "/" + group, "**/*.lean")
        conflicts = historical.keys() & subset.keys()
        if conflicts:
            raise ValueError(f"Ambiguous historical modules: {sorted(conflicts)}")
        historical.update(subset)
    catalog.update(historical)
    return [(NEW, current, set(current)), (OLD, catalog, set(historical))]


def closure(catalog, roots):
    selected = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name in selected:
            continue
        if name not in catalog:
            raise ValueError(f"Missing project import {name}")
        selected.add(name)
        for dep in catalog[name].imports():
            if dep.split(".")[0] not in {"Init", "Std", "Lean"}:
                pending.append(dep)
    return {name: catalog[name] for name in sorted(selected)}


def compile_one(source, compiler, destination):
    output = destination / source.path.with_suffix(".olean")
    output.parent.mkdir(exist_ok=True, parents=True)
    # Both package prefixes and the standard library are resolved from the
    # selected release. No previously compiled project object is on LEAN_PATH.
    call = subprocess.run(
        [*compiler, "-j1", "-o", str(output), str(source.path)],
        cwd=source.root,
        env={**os.environ, "LEAN_PATH": str(destination)},
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, errors="replace",
    )
    if call.returncode or re.search(r"\bsorryAx\b|declaration uses 'sorry'", call.stdout):
        raise RuntimeError(f"{source.repository_path}\n{call.stdout}")
    print(f"PASS {source.name}", flush=True)


def verify_group(sources, compiler, destination, jobs):
    remaining = set(sources)
    done = set()
    dependencies = {n: set(s.imports()) & sources.keys() for n, s in sources.items()}
    with ThreadPoolExecutor(jobs) as workers:
        while remaining:
            ready = sorted(n for n in remaining if dependencies[n] <= done)
            if not ready:
                raise ValueError(f"Cyclic module dependencies: {sorted(remaining)}")
            futures = [workers.submit(compile_one, sources[n], compiler, destination) for n in ready]
            for future in futures:
                future.result()
            done.update(ready)
            remaining.difference_update(ready)


def compiler_version(command, version):
    description = subprocess.check_output([*command, "--version"], text=True).strip()
    if not re.search(r"\bversion " + re.escape(version) + r"\b", description):
        raise ValueError(f"Expected Lean {version}, received {description}")
    return description


def receipt_entry(source):
    return {"module": source.name, "source": source.repository_path,
            "sha256": source.sha256(), "imports": source.imports(), "status": "pass"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean419", help="Lean 4.19.0 executable (default: elan run)")
    parser.add_argument("--lean435", help="Lean 4.35.0 executable (default: elan run)")
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3, 4), default=2)
    parser.add_argument("--sieve-root", type=Path,
                        default=HERE / ".." / ".." / ".." / "projects" / "certified-sieves")
    parser.add_argument("--receipt", type=Path, help="Write the replay results here")
    args = parser.parse_args()
    tools = {OLD: args.lean419, NEW: args.lean435}
    batches = []
    with tempfile.TemporaryDirectory(prefix="rsa-lean-") as tmp:
        for version, catalog, roots in groups(args.sieve_root.resolve()):
            command = ([str(Path(tools[version]).resolve())] if tools[version]
                       else ["elan", "run", "leanprover/lean4:v" + version, "lean"])
            release = compiler_version(command, version)
            selected = closure(catalog, roots)
            scratch = Path(tmp) / version
            scratch.mkdir()
            verify_group(selected, command, scratch, args.jobs)
            batches.append({"version": release, "roots": sorted(roots),
                            "modules": [receipt_entry(s) for s in selected.values()]})
    if args.receipt:
        args.receipt.write_text(json.dumps({"groups": batches}, indent=2) + "\n")
    print("All recovered sources and project dependencies passed.")


if __name__ == "__main__":
    main()
