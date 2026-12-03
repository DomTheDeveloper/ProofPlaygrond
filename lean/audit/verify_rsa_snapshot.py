"""Verify the complete RSA Lean snapshot against its SHA-256 inventory."""
import argparse
import hashlib
import json
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[2]
MANIFEST = Path(__file__).with_name("rsa-source-snapshot.json")
METADATA = {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}


def inventory(root):
    return {
        p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in root.rglob("*")
        if p.is_file() and (p.suffix == ".lean" or p.name in METADATA)
        and ".lake" not in p.relative_to(root).parts
    }


def check(root, expected):
    observed = inventory(root)
    differences = sorted(k for k in observed.keys() | expected.keys()
                         if observed.get(k) != expected.get(k))
    if differences:
        raise SystemExit(f"{root} differs at {len(differences)} paths:\n" +
                         "\n".join(differences))
    print(f"{len(expected)} paths matched in {root.relative_to(PROJECT)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-sources", action="store_true",
                        help="also check the source checkout at the recorded revision")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text())
    check(PROJECT / manifest["archive_root"], manifest["file_sha256"])
    if args.compare_sources:
        check(PROJECT / manifest["source_root"], manifest["file_sha256"])
