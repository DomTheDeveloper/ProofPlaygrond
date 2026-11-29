"""Reconstruct one historical study using its public evidence and editable source tree."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import shutil
import tempfile
from zipfile import ZipFile


CODE = Path(__file__).resolve().parent
ARTIFACTS = CODE.parents[1] / "artifacts" / "sawtooth-regulator"
RELEASES = json.loads((ARTIFACTS / "releases.json").read_text())


def stage(study, destination):
    release = RELEASES[study]
    archive = ARTIFACTS / "releases" / release["file"]
    if hashlib.sha256(archive.read_bytes()).hexdigest() != release["sha256"]:
        raise ValueError(f"The archived bytes have changed: {archive.name}")
    destination = destination.resolve()
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists():
        raise FileExistsError(f"Choose a new output directory: {destination}")
    with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
        tree = Path(temporary) / "study"
        tree.mkdir()
        with ZipFile(archive) as original:
            for info in original.infolist():
                if info.is_dir():
                    continue
                archive_path = PurePosixPath(info.filename)
                if archive_path.is_absolute() or ".." in archive_path.parts:
                    raise ValueError(f"Invalid archive member: {info.filename}")
                relative = archive_path.relative_to(release["prefix"])
                output = tree / relative
                output.parent.mkdir(parents=True, exist_ok=True)
                editable = CODE / study / relative
                if editable.is_file():
                    shutil.copyfile(editable, output)
                else:
                    with original.open(info) as reader, output.open("wb") as writer:
                        shutil.copyfileobj(reader, writer)
        tree.rename(destination)
    return destination


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=sorted(RELEASES))
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    print(stage(args.study, args.destination))
