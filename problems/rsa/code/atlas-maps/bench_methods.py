"""Head-to-head benchmark of the individual factoring equations.

Unlike bench_challenges.py (which times the integrated dispatcher), this pits the
single-equation solvers against each other on cohorts tuned to each one's niche,
so the trade-offs are explicit:

* balanced semiprimes with a random (wide) gap  -- SQUFOF vs Pollard rho
  (Fermat's one-step trick does not apply; this is SQUFOF's band)
* products of two primes = 1 mod 4              -- Euler (sum of two squares)
  vs Fermat vs rho
* one factor near a small rational multiple      -- Lehman vs Hart vs rho

Each solver runs under a fixed budget; a miss means "no factor within budget".
Times are medians over a few random samples per size. Reproducible via the seed.

    python bench_methods.py                 # default cohorts
    python bench_methods.py --samples 5 --json methods-benchmark.json
"""
import argparse
import json
import platform
import resource
from math import gcd, isqrt, prod
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter

import strategies as S
import generalized as G
from squfof import squfof
from quadratic_sieve import quadratic_sieve
from mpqs import mpqs


def rand_prime(rng, bits, residue_mod4=None):
    while True:
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if residue_mod4 is not None and x % 4 != residue_mod4:
            continue
        if S.is_probable_prime(x):
            return x


def timed(fn, n):
    t = perf_counter()
    f = fn(n)
    dt = perf_counter() - t
    ok = f is not None and 1 < f < n and n % f == 0
    return dt, ok


def run_cohort(name, sizes, methods, make_input, samples, rng):
    """methods: list of (label, callable n->factor_or_None). Returns rows."""
    rows = []
    for bits in sizes:
        inputs = [make_input(bits) for _ in range(samples)]
        rec = {"bits": bits, "methods": {}}
        for label, fn in methods:
            times, oks = [], 0
            for n in inputs:
                dt, ok = timed(fn, n)
                times.append(dt)
                oks += int(ok)
            rec["methods"][label] = {"median_ms": median(times) * 1e3,
                                     "solved": oks, "samples": samples}
        rows.append(rec)
    return {"cohort": name, "rows": rows}


def print_cohort(result):
    print(f"\n=== {result['cohort']} ===")
    labels = list(result["rows"][0]["methods"].keys())
    header = f"{'bits':>5} " + " ".join(f"{l:>16}" for l in labels)
    print(header)
    print("-" * len(header))
    for row in result["rows"]:
        cells = []
        best = min((m["median_ms"] for m in row["methods"].values()
                    if m["solved"]), default=None)
        for l in labels:
            m = row["methods"][l]
            if m["solved"] == 0:
                cells.append(f"{'miss':>16}")
            else:
                star = "*" if best is not None and abs(m["median_ms"] - best) < 1e-9 else " "
                cells.append(f"{m['median_ms']:>13.2f}{star}{m['solved']}")
        print(f"{row['bits']:>5} " + " ".join(cells))
    print("  (* = fastest solver that succeeded; trailing digit = #solved of samples)")


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--samples", type=int, default=3)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--max-balanced-bits", type=int, default=80)
    ap.add_argument("--max-qs-bits", type=int, default=96)
    ap.add_argument("--json", type=Path)
    args = ap.parse_args()
    rng = Random(args.seed)

    # method adapters (return a factor or None)
    squfof_m = lambda n: squfof(n, max_iters=1 << 23)[0]
    rho_m = lambda n: S.pollard_rho(n, max_iters=1 << 23)[0]
    fermat_m = lambda n: S.fermat_sieve(n, max_steps=1 << 16)[0]
    hart_m = lambda n: S.hart_olf(n, max_k=1 << 18)[0]
    lehman_m = lambda n: S.lehman(n, max_k=1 << 16)[0]
    euler_m = lambda n: G.euler_factor(n, cap=1 << 22)[0]

    cohorts = []

    # A. balanced, random wide gap: SQUFOF vs rho (Fermat misses, shown for contrast)
    bal_sizes = [b for b in (48, 56, 64, 72, 80, 88) if b <= args.max_balanced_bits]

    def balanced(bits):
        fb = bits // 2
        p = rand_prime(rng, fb)
        q = rand_prime(rng, fb)
        while q == p:
            q = rand_prime(rng, fb)
        return p * q
    cohorts.append(run_cohort("balanced, random wide gap (SQUFOF band)", bal_sizes,
                              [("squfof", squfof_m), ("pollard_rho", rho_m),
                               ("fermat", fermat_m)], balanced, args.samples, rng))

    # B. product of two primes = 1 mod 4: Euler's sum-of-squares equation
    def euler_input(bits):
        fb = bits // 2
        p = rand_prime(rng, fb, residue_mod4=1)
        q = rand_prime(rng, fb, residue_mod4=1)
        while q == p:
            q = rand_prime(rng, fb, residue_mod4=1)
        return p * q
    cohorts.append(run_cohort("two primes = 1 mod 4 (Euler sum of squares)",
                              [32, 36, 40, 44],
                              [("euler", euler_m), ("fermat", fermat_m),
                               ("pollard_rho", rho_m)], euler_input, args.samples, rng))

    # C. one factor near a small rational multiple of the other
    def rational(bits):
        fb = bits // 2
        q = rand_prime(rng, fb)
        a, b = rng.choice([(2, 1), (3, 1), (3, 2), (5, 2), (5, 3)])
        p = S.is_probable_prime
        cand = q * a // b
        while not p(cand):
            cand += 1
        return cand * q
    cohorts.append(run_cohort("factor near a small rational ratio",
                              [40, 48, 56, 64],
                              [("lehman", lehman_m), ("hart", hart_m),
                               ("pollard_rho", rho_m)], rational, args.samples, rng))

    # D. balanced, random wide gap, large: only the sub-exponential QS succeeds.
    qs_m = lambda n: quadratic_sieve(n)[0]
    mpqs_m = lambda n: mpqs(n)[0]
    rho_bounded = lambda n: S.pollard_rho(n, max_iters=1 << 22)[0]
    squ_bounded = lambda n: squfof(n, max_iters=1 << 21)[0]
    cohorts.append(run_cohort("balanced + large (sub-exponential territory; rho/SQUFOF O(N^1/4) miss)",
                              [b for b in (64, 80, 96, 112) if b <= args.max_qs_bits],
                              [("mpqs", mpqs_m), ("quadratic_sieve", qs_m),
                               ("pollard_rho", rho_bounded), ("squfof", squ_bounded)],
                              balanced, args.samples, rng))

    for c in cohorts:
        print_cohort(c)

    record = {
        "seed": args.seed, "samples": args.samples, "cohorts": cohorts,
        "hardware": {"cpu": next((s.split(":", 1)[1].strip()
                                  for s in Path("/proc/cpuinfo").read_text().splitlines()
                                  if s.startswith("model name")), "unknown"),
                     "python": platform.python_version(),
                     "peak_RSS_KiB": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss},
        "note": "median wall time per solver; 'miss' = no factor within the fixed budget. "
                "Pure-Python timings: rho's simple loop is fast for small factors, SQUFOF "
                "is competitive-to-faster for balanced splits in its band, Euler demonstrates "
                "the sum-of-squares equation, Lehman/Hart catch small rational ratios.",
    }
    if args.json:
        args.json.write_text(json.dumps(record, indent=2))
        print(f"\nwrote {args.json}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
