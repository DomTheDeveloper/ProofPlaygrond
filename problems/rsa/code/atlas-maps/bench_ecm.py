"""Benchmark ECM against rho and p-1 on medium factors (the roadmap experiment).

The challenge report's implementation priority was a factor-discovery backend for
the stages that dominate runtime (p-1, rho). ECM is that backend: its cost is set
by the size of the smallest factor, not by N, so it is the tool for a medium
factor hiding in a large cofactor. This pits ECM (stage 1+2) against Brent rho
and Pollard p-1 on N = p * Q, p the target medium factor and Q a large prime, so
the smallest factor is exactly p. Median wall time over a few samples per size.

Honest scope: this is the medium-factor regime. A balanced RSA modulus has
smallest factor ~sqrt(N); ECM is as hopeless there as rho/p-1. The point is the
crossover where ECM's factor-size cost beats rho's O(sqrt(p)).

    python bench_ecm.py                 # default
    python bench_ecm.py --samples 5 --max-bits 52 --json ecm-benchmark.json
"""
import argparse
import json
import platform
from math import gcd
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter

import strategies as S
from ecm import ecm


def rand_prime(rng, b):
    while True:
        x = rng.randrange(1 << (b - 1), 1 << b) | 1
        if S.is_probable_prime(x):
            return x


def timed(fn, n):
    t = perf_counter()
    f = fn(n)
    dt = perf_counter() - t
    return dt, (f is not None and 1 < f < n and n % f == 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--samples", type=int, default=3)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--cofactor-bits", type=int, default=80)
    ap.add_argument("--max-bits", type=int, default=48)
    ap.add_argument("--json", type=Path)
    args = ap.parse_args()
    rng = Random(args.seed)

    # B1 roughly tuned to the target factor size for ECM.
    b1_for = {24: 600, 28: 1200, 32: 2500, 36: 5000, 40: 11000, 44: 22000,
              48: 50000, 52: 110000, 56: 250000}
    sizes = [b for b in (24, 28, 32, 36, 40, 44, 48, 52, 56) if b <= args.max_bits]

    ecm_m = lambda n, b1: ecm(n, b1=b1, b2=b1 * 10, curves=300, seed=1)[0]
    rho_m = lambda n: S.pollard_rho(n, max_iters=1 << 24)[0]
    pm1_m = lambda n: S.pollard_pm1(n, b1=1 << 16, b2=1 << 20)[0]

    rows = []
    print(f"smallest factor in an N with a {args.cofactor_bits}-bit cofactor:")
    print(f"{'p bits':>7} {'ecm_ms':>12} {'rho_ms':>12} {'pm1_ms':>12}   (solved/N)")
    print("-" * 64)
    for fb in sizes:
        inputs = []
        for _ in range(args.samples):
            p = rand_prime(rng, fb)
            q = rand_prime(rng, args.cofactor_bits)
            inputs.append((p * q, p))
        res = {"factor_bits": fb}
        for name, fn in (("ecm", lambda n: ecm_m(n, b1_for[fb])),
                         ("rho", rho_m), ("pm1", pm1_m)):
            times, ok = [], 0
            for n, _ in inputs:
                dt, good = timed(fn, n)
                times.append(dt)
                ok += int(good)
            res[name] = {"median_ms": median(times) * 1e3, "solved": ok}
        rows.append(res)
        print(f"{fb:>7} "
              f"{res['ecm']['median_ms']:>9.1f}/{res['ecm']['solved']} "
              f"{res['rho']['median_ms']:>9.1f}/{res['rho']['solved']} "
              f"{res['pm1']['median_ms']:>9.1f}/{res['pm1']['solved']}")

    print("\nECM cost tracks the factor size (and B1), not N; rho ~ O(sqrt(p)) so it")
    print("overtakes ECM as p grows; p-1 succeeds only when p-1 is smooth. The crossover")
    print("is the point of adding ECM. None of this reaches a balanced RSA factor (~sqrt N).")
    record = {"samples": args.samples, "seed": args.seed,
              "cofactor_bits": args.cofactor_bits, "rows": rows,
              "hardware": {"cpu": next((s.split(":", 1)[1].strip()
                           for s in Path("/proc/cpuinfo").read_text().splitlines()
                           if s.startswith("model name")), "unknown"),
                           "python": platform.python_version()}}
    if args.json:
        args.json.write_text(json.dumps(record, indent=2))
        print(f"wrote {args.json}")


if __name__ == "__main__":
    main()
