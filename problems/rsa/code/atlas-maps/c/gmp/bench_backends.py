"""Measured backend comparison: p-1 vs Brent rho vs ECM (stage 1, stage 1+2),
in the GMP C core, at fixed budgets, on synthetic semiprimes and public
challenge sizes.

The From-Residues-to-Recovery report measured that p-1 and Brent rho consumed
98.48% of the Python solver's target-call time, with the cheap filters a tiny
slice, and flagged an ECM + native-bigint backend as the runtime lever. This
harness measures the C backend's stage costs with ECM now present. It times each
stage IN ISOLATION (all other stages off) by invoking atlasfactor_gmp as a
subprocess and measuring wall time, so the shares are directly comparable.

Honest scope: on balanced challenge-sized inputs no stage factors at any
feasible budget; for those the numbers are per-budget COST, not a factoring
result. Synthetic inputs small enough to be split show which stage wins there.
Subprocess startup (~ms) is included and noted. Pure standard library.
"""
import json
import subprocess
import time
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
BINARY = HERE / "atlasfactor_gmp"
OFF = ["--fermat", "0", "--lehman-mult", "0", "--lehman-sq", "0",
       "--pm1", "0", "--pp1", "0", "--rho-steps", "0", "--ecm-curves", "0"]


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n):
    n += 1
    if n % 2 == 0:
        n += 1
    while not is_prime(n):
        n += 2
    return n


def balanced(bits):
    q = next_prime((1 << (bits // 2)) + bits * 97)
    p = next_prime(q + (bits * 211))
    return p * q


def time_stage(N, extra):
    """Run atlasfactor_gmp with all stages off except `extra`; return (sec, status)."""
    args = [str(BINARY), str(N)] + OFF + extra
    t = time.perf_counter()
    out = subprocess.check_output(args, text=True)
    sec = time.perf_counter() - t
    return round(sec, 4), json.loads(out)["status"]


def stage_set(scale):
    """Budgets scaled for the input size (small for huge N so cost stays bounded)."""
    if scale == "small":   # synthetic, let stages actually try
        return [("pm1", ["--pm1", "100000"]),
                ("rho", ["--rho-steps", "131072", "--rho-restarts", "4"]),
                ("ecm1", ["--ecm-curves", "16", "--ecm-b1", "2000"]),
                ("ecm1+2", ["--ecm-curves", "16", "--ecm-b1", "2000", "--ecm-b2", "50000"])]
    return [("pm1", ["--pm1", "2000"]),           # huge N: cost-only, tiny budgets
            ("rho", ["--rho-steps", "4000", "--rho-restarts", "2"]),
            ("ecm1", ["--ecm-curves", "2", "--ecm-b1", "2000"]),
            ("ecm1+2", ["--ecm-curves", "2", "--ecm-b1", "2000", "--ecm-b2", "20000"])]


def read_challenge(label):
    path = HERE.parents[3] / "challenges.txt"
    for line in path.read_text().splitlines():
        line = line.strip()
        if line.startswith("#") or ":" not in line:
            continue
        name, val = line.split(":", 1)
        if name.strip() == label and val.strip().isdigit():
            return int(val.strip())
    return None


def run():
    rows = []
    for bits in (48, 60):
        N = balanced(bits)
        row = {"input": f"synthetic-{bits}bit", "N_bits": N.bit_length()}
        for name, extra in stage_set("small"):
            row[name] = time_stage(N, extra)
        rows.append(row)
    rsa = read_challenge("RSA-280")
    if rsa:
        row = {"input": "RSA-280", "N_bits": rsa.bit_length(),
               "note": "cost-only at tiny budgets; no stage factors a 928-bit balanced N"}
        for name, extra in stage_set("huge"):
            row[name] = time_stage(rsa, extra)
        rows.append(row)
    return rows


if __name__ == "__main__":
    print("# (seconds, status) per stage, each run in isolation; includes ~ms subprocess startup")
    for r in run():
        print(json.dumps(r))
