"""Check the RSA proof-coverage inventory against sources and cited earlier receipts."""
import argparse
from collections import Counter
import hashlib
import json
import re
import tarfile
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
    matched_projects = set()
    def package_root(path):
        return next(folder for folder in path.parents if (folder / "lean-toolchain").is_file())
    def package_inputs(folder):
        keys = {"lean-toolchain", "lake-manifest.json", "lakefile.toml"}
        return {
            f.relative_to(folder): hashlib.sha256(f.read_bytes()).hexdigest()
            for f in folder.rglob("*")
            if f.is_file() and ".lake" not in f.relative_to(folder).parts and
            (f.suffix == ".lean" or f.name in keys)
        }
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
        for check in row.get("equivalent_or_compatibility_checks", []):
            if check["kind"] == "earlier_same_source_module_and_pins":
                proof = rows[check["proof_copy"]]
                if row["source_sha256"] != proof["source_sha256"] or row["profile"] != proof["profile"] or not proof.get("earlier_passing_receipts"):
                    raise ValueError(f"Historical equivalence does not match checked source for {path}")
            if check["kind"] == "source_and_entire_pinned_project_identical_to_fresh_check":
                other = check["same_project_as"]
                project_pair = package_root(root / path), package_root(root / other)
                if project_pair not in matched_projects:
                    if package_inputs(project_pair[0]) != package_inputs(project_pair[1]):
                        raise ValueError(f"Different project contents for {path}")
                    matched_projects.add(project_pair)
                if not any(ch.get("object_sha256") == check["object_sha256"] for ch in rows[other].get("current_checks", [])):
                    raise ValueError(f"Equivalence has no matching checked object for {path}")
        if row.get("current_checks"):
            expected_class = "checked_this_run"
        elif row.get("earlier_passing_receipts") or historical or hosted:
            expected_class = "prior_receipt_source_match"
        elif row.get("equivalent_or_compatibility_checks"):
            expected_class = "equivalence_or_compatibility_only"
        elif path.endswith("/lakefile.lean"):
            expected_class = "build_configuration"
        else:
            expected_class = "unverified"
        if row["classification"] != expected_class:
            raise ValueError(f"Classification disagrees with evidence for {path}")
    ledger_name = "lean/receipts/2026-12-02-audit/directory-coverage.json"
    expected_receipts = data["earlier_receipt_sha256"]
    if set(receipts) != set(expected_receipts):
        raise ValueError("Historical receipt set differs")
    for filename, digest in expected_receipts.items():
        if hashlib.sha256((root / filename).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Historical receipt digest differs for {filename}")
    if ledger_name in receipts:
        ledger = json.loads(receipts[ledger_name])
        entry_by_path = {
            item["path"].removeprefix("problems/rsa/"): item
            for item in ledger["files"]
        }
        archive_info = ledger["evidence_archive"]
        archive = (root / ledger_name).parent / archive_info["path"]
        if hashlib.sha256(archive.read_bytes()).hexdigest() != archive_info["sha256"]:
            raise ValueError("Historical compiler-log archive digest differs")
        with tarfile.open(archive) as raw_logs:
            for path, row in rows.items():
                if ledger_name not in row.get("earlier_passing_receipts", []):
                    continue
                digest = row["source_sha256"]
                entry = entry_by_path[path]
                if entry["status"] not in {"passed_baseline_source", "passed_modified_source"} or entry["accepted_source_sha256"] != digest:
                    raise ValueError(f"No exact historical pass for {path}")
                checks = [
                    attempt for attempt in entry["attempts"]
                    if attempt.get("exit_code") == 0
                    and attempt.get("source_sha256") == digest
                    and attempt.get("profile") == row["profile"]
                    and attempt.get("receipt") == entry["accepted_receipt"]
                ]
                if not checks:
                    raise ValueError(f"No successful assigned-profile receipt for {path}")
                check = checks[0]
                if check.get("log_sha256") and "#" in check.get("log", ""):
                    member = check["log"].split("#", 1)[1]
                    if hashlib.sha256(raw_logs.extractfile(member).read()).hexdigest() != check["log_sha256"]:
                        raise ValueError(f"Compiler log digest differs for {path}")
    counts = dict(Counter(row["classification"] for row in rows.values()))
    if counts != data["counts"]:
        raise ValueError("Classification counts differ")
    print(f"Matched {len(rows)} paths and {len(receipts)} cited earlier receipt files.")
    print(json.dumps(counts, sort_keys=True))

if __name__ == "__main__":
    main()
