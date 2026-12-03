"""Verify synthetic fixtures and time N-only FLINT factorization count calls.

Each timed worker receives only N. A fresh interpreter measures the public API,
including its first FLINT import, full factorization, primality checks and count.
"""
import argparse
import json
import platform
import subprocess
import sys
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
from time import perf_counter

from collision_count import count_odd_semiprime_flint_factor


def verify_fixtures(data):
    """Check full-order primality certificates using Python integer arithmetic."""
    certificates = data["certificates"]

    @cache
    def is_certified_prime(n):
        if n < 1_000_000:
            return n > 1 and all(n % d != 0 for d in range(2, isqrt(n) + 1))
        witness, factors = certificates[str(n)]
        if any(not (1 < r < n) or e < 1 for r, e in factors):
            return False
        if prod(r**e for r, e in factors) != n - 1 or pow(witness, n - 1, n) != 1:
            return False
        return all(
            is_certified_prime(r) and gcd(pow(witness, (n - 1) // r, n) - 1, n) == 1
            for r, _ in factors
        )

    for case in data["fixtures"]:
        p, q, n = case["p"], case["q"], case["n"]
        exact_count = 4*n - 2*(p + q) + 1
        if not (
            2 < p < q and is_certified_prime(p) and is_certified_prime(q)
            and p*q == n and n.bit_length() == case["bits"] and exact_count == case["count"]
        ):
            raise ValueError(f"invalid fixture at bit length {case['bits']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", type=float, default=60, help="wall-time limit in seconds per input")
    parser.add_argument("--worker", type=int, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker is not None:
        start = perf_counter()
        result = count_odd_semiprime_flint_factor(args.worker)
        elapsed = perf_counter() - start
        print(json.dumps({"count": result, "seconds": elapsed}))
        return

    import flint

    data = json.loads(Path(__file__).with_name("flint_factor_fixtures.json").read_text())
    verify_fixtures(data)
    print(f"Python {platform.python_version()} / python-flint {flint.__version__} / FLINT {flint.__FLINT_VERSION__}")
    print("Single fresh process per sample; includes first FLINT import, full factorization, primality verification, and count.")
    print("All fixture primes independently certified before timing. Elapsed time is in seconds.")
    print("bits\tN\tC(N)\tseconds")
    for case in data["fixtures"]:
        command = [sys.executable, str(Path(__file__).resolve()), "--worker", str(case["n"])]
        try:
            run = subprocess.run(command, text=True, capture_output=True, timeout=args.timeout, check=True)
        except subprocess.TimeoutExpired:
            print(f"{case['bits']}\t{case['n']}\tUNRESOLVED\ttimeout({args.timeout:g})", flush=True)
            continue
        actual = json.loads(run.stdout)
        if actual["count"] != case["count"]:
            raise ValueError(f"incorrect result at bit length {case['bits']}")
        print(f"{case['bits']}\t{case['n']}\t{actual['count']}\t{actual['seconds']:.6f}", flush=True)


if __name__ == "__main__":
    main()
