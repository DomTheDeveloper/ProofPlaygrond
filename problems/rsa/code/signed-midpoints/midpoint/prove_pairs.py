"""Prove primality for the stored, constructed examples. FLINT's is_prime is a proving routine."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import json, time
from flint import fmpz

ROOT=Path(__file__).resolve().parent


def prove(value):
    start=time.monotonic()
    ok=int(fmpz(value).is_prime())
    if ok != 1:
        raise ValueError("factor failed the primality proof")
    return value, {"flint_is_prime": ok, "seconds": round(time.monotonic()-start,3)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=3)
    args=parser.parse_args()
    target=ROOT/"results"/"prime-proofs.json"
    checked=json.loads(target.read_text()) if target.exists() else {}
    cases=[]
    for path in sorted((ROOT/"results").glob("bit-*.json")):
        w=json.loads(path.read_text());cases.extend((w["left"],w["right"]))
    controls=ROOT/"results"/"boundary-controls.json"
    if controls.exists():cases.extend(json.loads(controls.read_text()).values())
    common=ROOT/"results"/"common-midpoint.json"
    if common.exists():
        obj=json.loads(common.read_text())
        cases.extend((obj["left"],obj["right"]))
    keys=sorted({row[k] for row in cases for k in ("p","q")}-set(checked))
    with ProcessPoolExecutor(args.workers) as pool:
        for val,rec in pool.map(prove,keys):
            checked[val]=rec
            target.write_text(json.dumps(checked,indent=2)+"\n")
    print(len(checked),"distinct proven primes")
if __name__=="__main__": main()
