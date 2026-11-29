"""Check every published release, archive member, editable source and linked evidence copy."""
import csv
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

from replay import ARTIFACTS, RELEASES


def digest(data):
    return sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify():
    with (ARTIFACTS / "members.tsv").open(newline="") as manifest:
        all_rows = list(csv.DictReader(manifest, delimiter="\t"))
    require({row["study"] for row in all_rows} == set(RELEASES), "Study names differ")
    members = sources = 0
    for study, release in RELEASES.items():
        package = ARTIFACTS / "releases" / release["file"]
        require(digest(package.read_bytes()) == release["sha256"], str(package))
        rows = [row for row in all_rows if row["study"] == study]
        with ZipFile(package) as archive:
            paths = [i.filename for i in archive.infolist() if not i.is_dir()]
            require(len(paths) == len(set(paths)) == len(rows) == release["files"], study)
            require(set(paths) == {row["original_path"] for row in rows}, study)
            for row in rows:
                data = archive.read(row["original_path"])
                require(digest(data) == row["sha256"], row["original_path"])
                members += 1
                if row["editable_source"]:
                    source = ARTIFACTS.parents[1] / row["editable_source"]
                    require(source.read_bytes() == data, str(source))
                    sources += 1
            if study == "recovery":
                for name in ("number-15", "recovered-factors", "target-excluded-suffixes", "summary"):
                    name += ".json"
                    expected = archive.read(release["prefix"] + name)
                    require((ARTIFACTS / "results" / name).read_bytes() == expected, name)

    report_hashes = json.loads((ARTIFACTS / "report-hashes.json").read_text())
    reports = {p.name: digest(p.read_bytes()) for p in (ARTIFACTS / "reports").glob("*.pdf")}
    require(report_hashes == reports, "Original reports differ")
    return {"releases": len(RELEASES), "original_members": members,
            "editable_originals": sources, "original_reports": len(reports)}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))

