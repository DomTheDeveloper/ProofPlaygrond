"""Cross-validate the C engine against the known-factor bank and measure the
C-vs-Python speedup. Run from code/atlas-maps/c/ after `make`.

Correctness: for every entry of codes/test_codes.json the C binary must return
either the exact known prime pair (verified by product) or an honest abstention --
never a wrong split. Speed: time C and Python on balanced semiprimes per size.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ATLAS = os.path.dirname(HERE)
sys.path.insert(0, ATLAS)
import factor_portfolio as fp  # noqa: E402

BIN = os.path.join(HERE, "factor")
TEST_CODES = os.path.join(ATLAS, "codes", "test_codes.json")


def run_c(nstr, seconds=30, extra=()):
    out = subprocess.run([BIN, nstr, "--seconds", str(seconds), "--seed", "1", *extra],
                         capture_output=True, text=True, timeout=seconds + 30)
    factors, complete, method = [], False, "none"
    for line in out.stdout.splitlines():
        if line.startswith("factored ="):
            body = line.split("=", 1)[1].strip()
            if "unfactored" in body or body == "(none)":
                factors = None
            else:
                for tok in body.split(" * "):
                    m = re.match(r"(\d+)(?:\^(\d+))?$", tok.strip())
                    if m:
                        factors.extend([int(m.group(1))] * int(m.group(2) or 1))
        elif line.startswith("complete ="):
            complete = "true" in line
            mm = re.search(r"method=(\S+)", line)
            if mm:
                method = mm.group(1)
    return factors, complete, method


def main():
    if not os.path.exists(BIN):
        print("build first: make"); sys.exit(2)
    codes = json.load(open(TEST_CODES))["codes"]
    solved = wrong = abstained = 0
    rows = []
    for c in codes:
        N, p, q = int(c["N"]), int(c["p"]), int(c["q"])
        factors, complete, method = run_c(c["N"], seconds=30)
        ok_wrong = False
        if complete and factors:
            prod = 1
            for f in factors:
                prod *= f
            if prod != N or sorted(factors) != sorted([p, q] if p != q else [p, p]):
                # allow further splitting only if product matches and all prime
                if prod == N and all(fp.is_probable_prime(f) for f in factors):
                    pass
                else:
                    ok_wrong = True
            if ok_wrong:
                wrong += 1
            else:
                solved += 1
        else:
            abstained += 1
        rows.append((c["label"], c["bits"], "solved" if complete and not ok_wrong
                     else ("WRONG" if ok_wrong else "abstain"), method))
    print("== correctness on test_codes.json ==")
    for label, bits, status, method in rows:
        print(f"  {label:<20} {bits:>4}b  {status:<7} {method}")
    print(f"  solved {solved}/{len(codes)}, abstained {abstained}, WRONG {wrong}")
    if wrong:
        print("  FAILURE: C engine returned a wrong split"); sys.exit(1)

    print("\n== C vs Python speedup (balanced semiprimes, median of 3) ==")
    import statistics
    import random
    rng = random.Random("ccspeed")

    def rp(bits):
        while True:
            x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if fp.is_probable_prime(x):
                return x
    print(f"  {'bits':>4}  {'C median':>10}  {'Py median':>10}  {'speedup':>8}  {'C/Py solved':>12}")
    for bits in (64, 80, 96, 112, 128):
        ns = [rp(bits // 2) * rp(bits - bits // 2) for _ in range(3)]
        ct, pt, cs, ps = [], [], 0, 0
        for N in ns:
            t = time.perf_counter(); fc, cc, _ = run_c(str(N), seconds=40); ct.append(time.perf_counter() - t); cs += cc
            t = time.perf_counter(); pr = fp.factor_integer(N, options=dict(fp.DEFAULT_OPTIONS)); pt.append(time.perf_counter() - t); ps += pr["status"] == "factored"
        cm, pm = statistics.median(ct), statistics.median(pt)
        sp = pm / cm if cm > 0 else float("inf")
        print(f"  {bits:>4}  {cm*1000:>9.1f}ms  {pm*1000:>9.1f}ms  {sp:>7.1f}x  {cs}/3 C  {ps}/3 Py")


if __name__ == "__main__":
    main()
