"""Restore one original experiment beside its audited Python and C++ sources."""
import argparse
from pathlib import Path, PurePosixPath
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
ARCHIVES = ROOT.parents[1] / "artifacts" / "signed-midpoints"
NAMES = {
    "harmonic-lattice": "Sawtooth-Harmonics-2048",
    "first-harmonic": "First-Harmonic-Blind-Results",
    "signed-values": "Signed-Sawtooth-Experiments",
    "midpoint": "RSA-2048-Midpoint-Evidence",
}


def restore(stage, directory):
    name = NAMES[stage]
    directory.mkdir(parents=True, exist_ok=False)
    with ZipFile(ARCHIVES / (name + ".zip")) as archive:
        for entry in archive.infolist():
            if entry.is_dir():
                continue
            path = PurePosixPath(entry.filename)
            if path.is_absolute() or ".." in path.parts:
                raise ValueError(path)
            if path.parts[0] == name:
                path = path.relative_to(name)
            output = directory / path
            output.parent.mkdir(parents=True, exist_ok=True)
            data = archive.read(entry)
            if path.suffix in {".py", ".cpp", ".hpp"}:
                checked = (ROOT / stage / path.name).read_bytes()
                if checked != data:
                    raise ValueError(f"Source differs from original: {path}")
            output.write_bytes(data)
    print(f"Restored {name} to {directory}. See README.md there for the original commands.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=NAMES)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    restore(args.stage, args.destination)
