"""Generate the small benchmark, or stage the public archived inputs when rebuilding."""
import csv
import json
import random
import sys
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"


def primes_upto(n):
    return [a for a in range(2, n + 1) if all(a % p for p in range(2, int(a**0.5) + 1))]


def prepare_small():
    primes = primes_upto(997)
    pairs = [(p, q) for p in primes for q in primes if 101 <= q < p and (p * q) % 4 == 3]
    random.Random(518379).shuffle(pairs)
    (DATA / "small_public.txt").write_text("".join(f"{p*q}\n" for p, q in pairs))
    (DATA / "small_labels.tsv").write_text("N\tP\tq\n" +
                                           "".join(f"{p*q}\t{p}\t{q}\n" for p, q in pairs))


def stage(inputs):
    with ZipFile(inputs / "sawtooth_pattern_factor.zip") as archive:
        prefix = "sawtooth_pattern_factor/data/"
        for cohort in ("fresh", "holdout"):
            for suffix in (".hex", "_labels.hex"):
                name = cohort + suffix
                (DATA / name).write_bytes(archive.read(prefix + name))
    with ZipFile(inputs / "fast_regulator_eval.zip") as archive:
        previous = json.loads(archive.read("jump_results.json"))["cases"]
        scalar = {row["n"]: dict(n=row["n"], lower=row["T"][0], upper=row["T"][1],
                                  source="jump_results.json") for row in previous if row.get("T")}
        for row in json.loads(archive.read("certificates.json"))["cases"]:
            scalar[row["n"]] = dict(n=row["n"], lower=row["T_lo"], upper=row["T_hi"],
                                    source="certificates.json")
        (DATA / "archived_T.json").write_text(json.dumps(list(scalar.values()), indent=2) + "\n")


if __name__ == "__main__":
    prepare_small()
    if len(sys.argv) > 1:
        stage(Path(sys.argv[1]))
