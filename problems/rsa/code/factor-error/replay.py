"""Reassemble the four archived studies and check the original per-member SHA-256s."""
import argparse
import csv
import hashlib
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parents[1] / "artifacts" / "factor-error"


def materialize(destination):
    destination.mkdir(parents=True, exist_ok=True)
    if any(destination.iterdir()):
        raise ValueError("Choose an empty output directory.")
    with (EVIDENCE / "members.tsv").open() as index, zipfile.ZipFile(EVIDENCE / "experimental-data.zip") as data:
        entries = list(csv.DictReader(index, delimiter="\t"))
        for row in entries:
            name = Path(row["original_path"])
            if name.is_absolute() or ".." in name.parts:
                raise ValueError(f"Invalid member path {name}")
            payload = (HERE / name).read_bytes() if row["location"] == "code/factor-error/" else data.read(name.as_posix())
            if len(payload) != int(row["bytes"]) or hashlib.sha256(payload).hexdigest() != row["sha256"]:
                raise ValueError(f"Integrity check failed for {name}")
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(payload)
    print(f"Verified and restored {len(entries)} archived files in {destination}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    materialize(parser.parse_args().output)
