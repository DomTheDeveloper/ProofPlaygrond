"""Measure the N-only localisation of S = p + q, honestly, on known-factor codes.

Part A (retention + free narrowing), over mirror_codes.json at every size: the true
S always lies in the interval and in the single forced residue class, and the forced
class removes only a CONSTANT handful of bits while the interval grows like bits(N)/2.

Part B (decode + the wall), over the small balanced test_codes: the residue sieve
pins S to the true value, but only after SCREENING the interval, and that screening
count grows like 2^(bits(N)/2) -- the exponential wall. Decoding succeeds for small
N and becomes infeasible exactly as the interval outgrows a walkable size.

Conclusion the numbers support: free N-only narrowing of S is O(1) bits beyond the
interval; everything that scales with N is paid for by a subexponential screen. A
cheaper measurement that narrowed S further would be a factoring advance; none here
does. Writes artifacts/solver-strength/portfolio-ext/s-narrowing.json.
"""
from __future__ import annotations

import json
import os
import sys
from math import log2
from time import perf_counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sum_locator import locate_sum, forced_residue, sum_interval, try_decode

CODES = os.path.join(HERE, "codes")
OUT = os.path.normpath(os.path.join(HERE, "..", "..", "artifacts", "solver-strength",
                                    "portfolio-ext", "s-narrowing.json"))


def part_a():
    data = json.load(open(os.path.join(CODES, "mirror_codes.json")))["mirrors"]
    rows = []
    retained = total = 0
    for name, mirrors in data.items():
        for m in mirrors:
            N, p, q = int(m["N"]), int(m["p"]), int(m["q"])
            S = p + q
            lo, hi = sum_interval(N)
            M, s0 = forced_residue(N)
            in_iv = lo <= S <= hi
            in_cls = (S % M) == s0
            retained += (in_iv and in_cls); total += 1
            rows.append({"mirror": m["mirror_id"], "bits": N.bit_length(),
                         "in_interval": in_iv, "in_forced_class": in_cls,
                         "interval_bits": round(log2(hi - lo), 2),
                         "forced_removes_bits": round(log2(M), 2)})
    # Summarise by size.
    by_bits = {}
    for r in rows:
        by_bits.setdefault(r["bits"], []).append(r)
    summary = []
    for bits in sorted(by_bits):
        g = by_bits[bits]
        summary.append({"bits": bits, "n": len(g),
                        "interval_bits": round(sum(x["interval_bits"] for x in g)/len(g), 1),
                        "forced_removes_bits": round(sum(x["forced_removes_bits"] for x in g)/len(g), 2)})
    return {"retained": retained, "total": total, "by_size": summary}


def part_b():
    codes = json.load(open(os.path.join(CODES, "test_codes.json")))["codes"]
    rows = []
    for c in codes:
        if c["family"] != "balanced" or c["bits"] > 64:
            continue   # only the walkable balanced sizes
        N, p, q = int(c["N"]), int(c["p"]), int(c["q"])
        lo, hi = sum_interval(N)
        t = perf_counter()
        fac, screened, square_tested, exhausted = try_decode(N, max_screened=1 << 22)
        dt = perf_counter() - t
        ok = fac is not None and set(fac) == {p, q}
        rows.append({"label": c["label"], "bits": N.bit_length(),
                     "interval_bits": round(log2(hi - lo), 2),
                     "decoded": ok, "screened": screened, "square_tested": square_tested,
                     "log2_screened": round(log2(screened), 1) if screened else 0,
                     "seconds": round(dt, 3)})
    return rows


def main():
    print("Part A: true S retained, and free narrowing is constant (mirrors)")
    a = part_a()
    print(f"  true S in interval AND forced class: {a['retained']}/{a['total']} mirrors")
    print(f"  {'bits':>5}  {'interval_bits':>13}  {'forced_removes_bits':>19}")
    for s in a["by_size"]:
        print(f"  {s['bits']:>5}  {s['interval_bits']:>13}  {s['forced_removes_bits']:>19}")
    print("\nPart B: decode by screening the interval -- the cost grows ~2^(bits/2)")
    b = part_b()
    print(f"  {'label':>16}  {'bits':>4}  {'decoded':>7}  {'screened':>10}  {'log2':>5}  {'sq.tests':>8}  {'s':>6}")
    for r in b:
        print(f"  {r['label']:>16}  {r['bits']:>4}  {str(r['decoded']):>7}  {r['screened']:>10}  "
              f"{r['log2_screened']:>5}  {r['square_tested']:>8}  {r['seconds']:>6}")
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump({"schema": "s-narrowing/v1", "part_a_retention_and_free_bits": a,
               "part_b_decode_and_screening_cost": b,
               "conclusion": "free N-only narrowing of S beyond the interval is O(1) bits "
                             "(fixed forced modulus); the rest is a subexponential screen. "
                             "No cheap N-only measurement here narrows S further."},
              open(OUT, "w"), indent=1)
    print(f"\nwrote {OUT}")


if __name__ == "__main__":
    main()
