"""Check RSA Lean sources and Lake pins against their archive in a Git revision."""
import argparse
import os
import posixpath
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "problems/rsa/"
ARCHIVE = "lean/archive/rsa/"
PROJECT_FILES = {"lean-toolchain", "lake-manifest.json", "lakefile.toml"}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def selected(path):
    return path.endswith(".lean") or posixpath.basename(path) in PROJECT_FILES


def entries(tree):
    result = {}
    for record in git("ls-tree", "-r", "-z", "--full-tree", tree).split(b"\0"):
        if record:
            header, path = record.split(b"\t", 1)
            mode, _, blob = header.decode("ascii").split()
            result[os.fsdecode(path)] = (mode, blob)
    return result


def resolved_blob(files, path):
    seen = set()
    while files[path][0] == "120000":
        if path in seen:
            raise ValueError(f"Cyclic source link at {path}")
        seen.add(path)
        target = os.fsdecode(git("cat-file", "blob", files[path][1]))
        path = posixpath.normpath(posixpath.join(posixpath.dirname(path), target))
        if path not in files:
            raise ValueError(f"Source link has no tracked target at {path}")
    return files[path]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", nargs="?", default="HEAD")
    args = parser.parse_args()
    tree = git("rev-parse", "--verify", "--end-of-options",
               args.revision + "^{tree}").decode().strip()
    files = entries(tree)
    sources = {p.removeprefix(SOURCE): resolved_blob(files, p)
               for p in files if p.startswith(SOURCE) and selected(p)}
    archived = {p.removeprefix(ARCHIVE): entry for p, entry in files.items()
                if p.startswith(ARCHIVE) and selected(p)}
    if not sources:
        raise SystemExit("No RSA sources found")
    errors = []
    for path in sorted(sources.keys() | archived.keys()):
        if path not in sources:
            errors.append(f"Archive only: {path}")
        elif path not in archived:
            errors.append(f"Missing: {path}")
        elif sources[path] != archived[path]:
            errors.append(f"Content or mode differs: {path}")
    if errors:
        raise SystemExit("\n".join(errors))
    lean = sum(path.endswith(".lean") for path in sources)
    print(f"{lean} Lean files and {len(sources) - lean} additional project files match ({tree}).")


if __name__ == "__main__":
    main()
