"""Finish arithmetic row bisection on the 48 generated 24- to 96-bit products.

The only inputs are public products and intervals previously produced from them.
Store the exact cutoffs, the direction at each cutoff and the verified product.
"""
import argparse
import json
from math import gcd
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter
from bounds import feasible

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"


def half_has_divisor(n, a, b):
    product = 1
    for candidate in range(a, b + 1):
        product = product * candidate % n
    return gcd(product, n) > 1


def search(n, evidence, exe):
    start = perf_counter()
    lower, upper = feasible(n)
    lo, hi = int(evidence["row_low"]), int(evidence["row_high"])
    assert lower <= lo <= hi <= upper and n.bit_length() <= 96
    path = []
    refinements = []
    while lower <= upper:
        t = (lower + upper) // 2
        if n % t == 0:
            path.append([str(t), "="])
            assert t * (n // t) == n
            return {"p": str(t), "q": str(n//t), "path": path, "refinements": refinements,
                    "seconds_after_first_interval": perf_counter()-start}
        if lo <= t <= hi and hi-lo > 1000000:
            result = subprocess.run([exe, "1048576", "32000000", "subinterval"],
                                    input=f"{n} {lo} {hi}\n", text=True, capture_output=True, check=True)
            r = json.loads(result.stdout)
            newlo, newhi = int(r["low"]), int(r["high"])
            assert lo <= newlo <= newhi <= hi
            refinements.append([str(newlo), str(newhi)])
            lo, hi = newlo, newhi
        if hi < t:
            left = True
        elif lo > t:
            left = False
        else:
            assert hi-lo <= 1000000
            left = half_has_divisor(n, lo, t)
        if left:
            upper = t-1
            hi = min(hi, upper)
            path.append([str(t), "L"])
        else:
            lower = t+1
            lo = max(lo, lower)
            path.append([str(t), "R"])
        assert lower <= lo <= hi <= upper
    raise ArithmeticError("lost the promised row")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DATA/"full-paths.json")
    args = parser.parse_args()
    all_rows = {}
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp)/"blocks"
        subprocess.run(["g++", "-std=c++17", "-O3", str(ROOT/"block_read.cpp"),
                        "-lgmpxx", "-lgmp", "-o", str(exe)], check=True)
        for bits in range(24, 97, 8):
            tag = f"bits{bits}"
            products = json.loads((DATA/(tag+"-products.json")).read_text())
            evidence = json.loads((DATA/(tag+"-blocks.json")).read_text())
            for key, s in products.items():
                all_rows[key] = search(int(s), evidence[key], exe)
            print(bits, len(products), "verified products", flush=True)
    args.output.write_text(json.dumps(all_rows, indent=2)+"\n")


if __name__ == "__main__":
    main()
