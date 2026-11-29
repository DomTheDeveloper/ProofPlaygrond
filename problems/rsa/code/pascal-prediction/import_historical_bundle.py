"""Import historical experiment sources and data from the registered 2026 archive.

The archive is pinned by SHA-256 in ../../SOURCE-REGISTER.tsv. Existing files must
have identical bytes. Preserve original relative names below their scientific role.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
from tempfile import NamedTemporaryFile
from zipfile import ZipFile

EXPECTED = "1f181424e3c31a5080100e3f09eb4c427d0ee9de9c2b80e6b7f224091288aad1"
RSA = Path(__file__).resolve().parents[2]
SOURCE = {".py", ".cpp", ".hpp", ".cc", ".c", ".h", ".ipynb", ".sh"}


def plan(archive, destination):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != EXPECTED:
        raise ValueError("archive differs from the registered One-Bit-Pascal-Proofs.zip")
    pending = {}
    manifest = {}
    with ZipFile(archive) as bundle:
        damaged = bundle.testzip()
        if damaged is not None:
            raise ValueError(f"CRC failure in {damaged}")
        for info in bundle.infolist():
            name = PurePosixPath(info.filename)
            if name.is_absolute() or ".." in name.parts or "\\" in info.filename:
                raise ValueError(f"invalid member path: {name}")
            if info.is_dir():
                continue
            raw = bundle.read(info)
            digest = hashlib.sha256(raw).hexdigest()
            if name.as_posix() in manifest:
                raise ValueError(f"duplicate ZIP member: {name}")
            manifest[name.as_posix()] = {"bytes": len(raw), "sha256": digest}
            ext = name.suffix.lower()
            # Lean and paper source are already in the historical projects and
            # the canonical paper directory. Preserve names in the manifest.
            if ext in SOURCE:
                target = destination / "code/pascal-one-bit" / name
            elif ext in {".json", ".csv", ".tsv", ".txt", ".log", ".gz", ".npz", ".bin", ".dat"}:
                target = destination / "witness/pascal-one-bit" / name
            else:
                continue
            pending[target] = raw
    index = destination / "witness/pascal-one-bit/archive-manifest.json"
    pending[index] = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    for target, data in pending.items():
        if target.exists() and target.read_bytes() != data:
            raise FileExistsError(target)
    return pending


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--rsa-directory", type=Path, default=RSA)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    files = plan(args.archive, args.rsa_directory)
    if args.write:
        for path, contents in files.items():
            if not path.exists():
                path.parent.mkdir(parents=True, exist_ok=True)
                with NamedTemporaryFile(dir=path.parent, delete=False) as stream:
                    temporary = Path(stream.name)
                    try:
                        stream.write(contents)
                    except BaseException:
                        temporary.unlink(missing_ok=True)
                        raise
                try:
                    os.link(temporary, path)
                except FileExistsError:
                    if path.read_bytes() != contents:
                        raise
                finally:
                    temporary.unlink(missing_ok=True)
    for path in files:
        print(path.relative_to(args.rsa_directory))


if __name__ == "__main__":
    main()
