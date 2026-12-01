"""Run the lattice recovery stage on a challenge file, using only N.

The lattice consumes a reading that pins the larger factor within ~N**(1/4).
From N alone the only anchor is p0 = floor(sqrt(N)); it is within N**(1/4) of p
exactly when |p - sqrt(N)| ~ (p-q)/2 <= N**(1/4), i.e. the factors are very
close. This script attempts recovery from that anchor for every challenge and
reports what the anchor can and cannot reach -- the N -> hint wall, measured.

    python lattice_on_challenges.py ../../challenges.txt
    python lattice_on_challenges.py ../atlas-maps/challenges.txt --json out.json
"""
import argparse
import json
import re
from math import isqrt
from pathlib import Path
from time import perf_counter

import lattice_recovery as L
from rounded_hints import floor_root


def parse(path):
    """Yield (label, N, known_factors or None) from either challenge format."""
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        known = None
        m = re.search(r"expect=([0-9*]+)", line)
        if m:
            known = sorted(int(x) for x in m.group(1).split("*"))
        if ":" in line.split()[0] + ":":
            # "LABEL: N" form
            parts = line.split(":", 1)
            if len(parts) == 2 and parts[1].strip().split()[:1] and parts[1].strip()[0].isdigit():
                label = parts[0].strip()
                n = int(re.search(r"\d+", parts[1]).group())
                yield label, n, known
                continue
        # "N tag ..." form
        mm = re.match(r"(\d+)\s+(\S+)", line)
        if mm:
            yield mm.group(2), int(mm.group(1)), known


def attempt(n, *, cap_bits=96, time_budget=20.0):
    """Lattice recovery from the only N-derivable anchor p0 = floor(sqrt(N))."""
    if n < 4 or n % 2 == 0:
        return {"cracked": n % 2 == 0 and n > 2, "factor": 2 if n % 2 == 0 else None}
    p0 = isqrt(n)
    quarter = floor_root(n, 4)
    # X must stay within the chosen m's Coppersmith reach (< N**(1/4)); N**(1/6)
    # is a safe choice for m=3. The fundamental limit is still N**(1/4): larger m
    # approaches it. Cap for speed on huge N (which are unreachable regardless).
    m = 3 if n.bit_length() <= 320 else 1
    X = min(floor_root(n, 6), 1 << cap_bits)
    if X < 1:
        X = 1
    t0 = perf_counter()
    factor = L.recover_factor_near(n, p0, X, m=m, t=m)
    return {"cracked": factor is not None, "factor": factor,
            "anchor_X_bits": X.bit_length(), "quarter_bits": quarter.bit_length(),
            "elapsed_s": perf_counter() - t0}


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("file")
    ap.add_argument("--cap-bits", type=int, default=96)
    ap.add_argument("--json", type=Path)
    args = ap.parse_args()

    rows = list(parse(args.file))
    results = []
    cracked = 0
    print(f"{'label':<16} {'Nbits':>6} {'result':<10} {'|p-√N| bits':>12} {'N^1/4 bits':>11} reason")
    print("-" * 86)
    for label, n, known in rows:
        res = attempt(n, cap_bits=args.cap_bits)
        quarter = floor_root(n, 4)
        dist_bits = reach = None
        if known and len(known) == 2:
            p = max(known)
            dist = abs(p - isqrt(n))
            dist_bits = dist.bit_length()
            reach = dist <= quarter
        ok = res["cracked"]
        cracked += int(ok)
        if ok:
            reason = f"recovered factor {res['factor']}"
        elif reach is False:
            reason = "factor gap exceeds N^1/4 (anchor out of reach)"
        elif known is None:
            reason = "no reading; balanced modulus, gap ~ sqrt(N) >> N^1/4"
        else:
            reason = "within reach but lattice params modest"
        db = str(dist_bits) if dist_bits is not None else "-"
        print(f"{label:<16} {n.bit_length():>6} {'CRACKED' if ok else 'no':<10} "
              f"{db:>12} {quarter.bit_length():>11} {reason}")
        results.append({"label": label, "N_bits": n.bit_length(), "cracked": ok,
                        "factor": str(res["factor"]) if res["factor"] else None,
                        "dist_to_sqrtN_bits": dist_bits, "quarter_bits": quarter.bit_length(),
                        "within_reach": reach})
    print(f"\nlattice-from-sqrt(N): cracked {cracked}/{len(rows)}")
    print("Cracked == factors within N^1/4 of sqrt(N) (very close pair). The RSA")
    print("cohort is balanced, so p-q ~ sqrt(N) >> N^1/4: the anchor cannot reach it,")
    print("and no reading is derivable from N (that step is factoring).")
    if args.json:
        args.json.write_text(json.dumps(
            {"file": Path(args.file).name, "cracked": cracked, "total": len(rows),
             "results": results}, indent=2))
        print(f"wrote {args.json}")


if __name__ == "__main__":
    main()
