"""Check the RSA proof-coverage inventory against sources and cited earlier receipts."""
import argparse
from collections import Counter
import hashlib
import json
import re
import zipfile
from pathlib import Path

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("--quadratic-zip", type=Path, help="optional original archive to validate its source files, environment pins and transcript")
    args = parser.parse_args()
    data = json.loads(args.coverage.read_text())
    root = args.repo / data["source_root"]
    rows = data["files"]
    paths = {p.relative_to(root).as_posix() for p in root.rglob("*.lean")}
    if paths != set(rows):
        raise ValueError("Source inventory differs from covered paths")
    receipts = {}
    for path, row in rows.items():
        digest = hashlib.sha256((root / path).read_bytes()).hexdigest()
        if digest != row["source_sha256"]:
            raise ValueError(f"Source digest differs for {path}")
        hosted = row.get("earlier_hosted_build")
        if hosted:
            raw = (root/path).read_bytes()
            oid = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            if hosted["source_sha256"] != digest or hosted["source_git_blob"] != oid or hosted["job_conclusion"] != "success":
                raise ValueError(f"Different hosted build identity for {path}")
        historical = row.get("earlier_bundled_build")
        if historical:
            registry = json.loads((root / historical["registry"]).read_text())
            pin = next(x for x in registry if x["name"] == historical["registry_entry"])
            if pin["sha256"] != historical["archive_sha256"]:
                raise ValueError(f"Different registry archive for {path}")
            report = (root / historical["transcript"]).read_bytes()
            header, sep, raw = report.partition(b"\n")
            if not sep or hashlib.sha256(report).hexdigest()!=historical["repo_transcript_sha256"] or hashlib.sha256(raw).hexdigest()!=historical["zip_transcript_sha256"]:
                raise ValueError(f"Different published transcript for {path}")
            m = Path(path).stem
            body = raw.decode()
            if historical["compiler"] not in body or "Build completed successfully (1488 jobs)." not in body or not re.search(r"Built " + m + r" \(", body):
                raise ValueError(f"Missing historical compiler evidence for {path}")
            if args.quadratic_zip:
                archive = args.quadratic_zip
                if hashlib.sha256(archive.read_bytes()).hexdigest() != pin["sha256"]:
                    raise ValueError("Quadratic archive hash differs")
                with zipfile.ZipFile(archive) as z:
                    member = historical["zip_source_member"]
                    folder = member.rsplit("/",1)[0] + "/"
                    if z.read(member) != (root/path).read_bytes() or z.read(folder + "verification.txt") != raw:
                        raise ValueError(f"Different original member for {path}")
                    for name, expected in historical["project_files"].items():
                        if hashlib.sha256(z.read(folder+name)).hexdigest() != expected:
                            raise ValueError(f"Different original project input {name}")
                    manifest=json.loads(z.read(folder+"lake-manifest.json"))
                    rev=next(pkg["rev"] for pkg in manifest["packages"] if pkg["name"]=="mathlib")
                    if historical["mathlib"]!=rev or z.read(folder+"lean-toolchain").decode().strip()!=historical["toolchain"]:
                        raise ValueError("Different Mathlib or Lean pin")
        for receipt in row.get("earlier_passing_receipts", []):
            if Path(receipt).is_absolute() or ".." in Path(receipt).parts:
                raise ValueError(f"Receipt must be relative to the recorded repository root: {receipt}")
            if receipt not in receipts:
                receipts[receipt] = (root / receipt).read_text()
            if digest not in receipts[receipt]:
                raise ValueError(f"No matching hash for {path} in {receipt}")
    counts = dict(Counter(row["classification"] for row in rows.values()))
    if counts != data["counts"]:
        raise ValueError("Classification counts differ")
    print(f"Matched {len(rows)} paths and {len(receipts)} cited earlier receipt files.")
    print(json.dumps(counts, sort_keys=True))

if __name__ == "__main__":
    main()
