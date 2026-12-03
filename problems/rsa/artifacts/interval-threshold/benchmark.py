"""Cold-call benchmark of exact divisor intervals on synthetic odd semiprimes."""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import random
import sys
from math import gcd, isqrt
from pathlib import Path
from statistics import median
from time import perf_counter_ns

RSA = Path(__file__).resolve().parents[2]
KERNEL = RSA / "code/batched-evaluation/evaluator_batch/batch_kernel.py"
sys.path.insert(0, str(KERNEL.parent))
from batch_kernel import OperationCounts, PolynomialKernel


def direct(n: int, lo: int, hi: int) -> tuple[bool, int]:
    for count, candidate in enumerate(range(lo, hi + 1), 1):
        if n % candidate == 0:
            return True, count
    return False, max(0, hi - lo + 1)


def streamed_residue(n: int, lo: int, hi: int, *, stride: int = 1) -> int:
    residue = 1
    for candidate in range(lo, hi + 1, stride):
        residue = residue * candidate % n
    return residue


def blocks(
    n: int, lo: int, hi: int, *, stride: int = 1, counts: OperationCounts | None = None
) -> tuple[int, int]:
    """Compute the interval's progression product and gcd in Z/NZ."""
    kernel = PolynomialKernel(n, counts)
    width = max(0, (hi - lo) // stride + 1)
    if not width:
        return 1, 1
    side = isqrt(width - 1) + 1
    full, tail = divmod(width, side)
    residue = 1
    if full:
        roots = [-stride * j for j in range(side)]
        polynomial = kernel.product_tree(roots).root
        starts = [lo + stride * side * k for k in range(full)]
        for value in kernel.multipoint(polynomial, starts):
            residue = kernel.scalar_product(residue, value)
    tail_start = lo + stride * side * full
    for j in range(tail):
        residue = kernel.scalar_product(residue, tail_start + stride * j)
    return residue, kernel.gcd_with_modulus(residue)


def exact(g: int, lo: int, hi: int) -> bool:
    """Use the returned factor, not merely the presence of a nonunit."""
    return lo <= g <= hi


def prime(n: int) -> bool:
    return n == 2 or (n > 2 and n % 2 != 0 and all(n % d for d in range(3, isqrt(n) + 1, 2)))


def next_prime(start: int) -> int:
    candidate = start | 1
    while not prime(candidate):
        candidate += 2
    return candidate


def check_one(n: int, q: int, lo: int, hi: int) -> tuple[bool, bool]:
    expected = lo <= q <= hi
    assert direct(n, lo, hi)[0] == expected, (n, lo, hi)
    scalar = streamed_residue(n, lo, hi)
    block, block_gcd = blocks(n, lo, hi)
    assert scalar == block, (n, lo, hi, scalar, block)
    assert gcd(scalar, n) == block_gcd
    assert block_gcd in (1, q), (n, lo, hi, block_gcd)
    assert exact(block_gcd, lo, hi) == expected, (n, lo, hi, block_gcd)
    odd_lo = lo | 1
    odd_residue, odd_gcd = blocks(n, odd_lo, hi, stride=2)
    assert odd_residue == streamed_residue(n, odd_lo, hi, stride=2)
    assert exact(odd_gcd, lo, hi) == expected, (n, lo, hi, odd_gcd)
    return expected, not expected and block_gcd != 1


def verify() -> dict[str, int]:
    hits = aliases = cases = 0
    primes = [p for p in range(3, 36, 2) if prime(p)]
    for q in primes:
        for p in (p for p in primes if p > q):
            n = p * q
            for lo in range(2, isqrt(n) + 1):
                for hi in range(lo, isqrt(n) + 1):
                    hit, alias = check_one(n, q, lo, hi)
                    hits += hit
                    aliases += alias
                    cases += 1

    rng = random.Random(20261202)
    for _ in range(250):
        q = next_prime(rng.randrange(1_000, 10_000))
        p = next_prime(rng.randrange(10_001, 100_000))
        n = p * q
        lo = rng.randint(2, isqrt(n))
        hi = min(isqrt(n), lo + rng.randrange(2048))
        hit, alias = check_one(n, q, lo, hi)
        hits += hit
        aliases += alias
        cases += 1
    return {"checked_intervals": cases, "true_intervals": hits, "naive_gcd_false_positives": aliases}


def timed(repeats: int, call) -> float:
    observations = []
    for _ in range(repeats):
        start = perf_counter_ns()
        call()
        observations.append(perf_counter_ns() - start)
    return round(median(observations) / 1000, 2)


def benchmark_row(n: int, q: int, lo: int, hi: int, case: str, repeats: int) -> dict:
    truth, direct_count = direct(n, lo, hi)
    residue = streamed_residue(n, lo, hi)
    g = gcd(n, residue)
    widths = {}
    for stride in (1, 2):
        start = lo if stride == 1 else lo | 1
        stats = OperationCounts()
        block_residue, candidate = blocks(n, start, hi, stride=stride, counts=stats)
        assert block_residue == streamed_residue(n, start, hi, stride=stride)
        assert exact(candidate, lo, hi) == truth == (lo <= q <= hi)
        widths[str(stride)] = {
            "median_us": timed(repeats, lambda: blocks(n, start, hi, stride=stride)),
            "gcd": candidate,
            "modular_products": stats.modular_products,
            "modular_reductions": stats.modular_reductions,
            "packed_integer_products": stats.packed_integer_products,
            "max_packed_operand_bits": stats.max_packed_operand_bits,
            "product_tree_leaves": stats.product_tree_leaves,
            "gcd_euclidean_steps": stats.gcd_euclidean_steps,
        }

    return {
        "case": case, "modulus": n, "lo": lo, "hi": hi, "width": hi - lo + 1, "truth": truth,
        "direct": {"remainders": direct_count, "median_us": timed(repeats, lambda: direct(n, lo, hi))},
        "streamed": {
            "modular_products": hi - lo + 1, "gcd": g,
            "median_us": timed(repeats, lambda: gcd(n, streamed_residue(n, lo, hi))),
        },
        "multipoint": widths,
    }


def run_benchmark(repeats: int) -> list[dict]:
    q, p = next_prime(150_000), next_prime(4_000_000)
    n = p * q
    rows = []
    for width in (16, 256, 4096, 65536, 131072, 524288):
        if width < q:
            # The positive case places q at the right end. The negative case
            # contains no multiple of q. The alias starts at the next multiple.
            cases = (
                (q - width + 1, q, "hit-last"),
                (2, 1 + width, "clean-miss"),
                (2 * q, 2 * q + width - 1, "multiple-miss"),
            )
        else:
            cases = (
                (2, width + 1, "hit"),
                (q + 1, q + width, "multiple-miss"),
            )
        for lo, hi, case in cases:
            assert 2 <= lo <= hi <= isqrt(n)
            rows.append(benchmark_row(n, q, lo, hi, case, repeats))
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--output", type=Path, default=Path("results.json"))
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    report = {
        "python": platform.python_version(),
        "platform": platform.platform(),
        "kernel_sha256": hashlib.sha256(KERNEL.read_bytes()).hexdigest(),
        "seed": 20261202,
        "median_repeats": args.repeats,
        "timing_note": "Each fresh timed call charges all setup. Work counts are collected separately.",
        "verification": verify(),
        "benchmarks": run_benchmark(args.repeats),
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["verification"]))
    for row in report["benchmarks"]:
        print(
            f'{row["width"]:>7} {row["case"]:>13} '
            f'{row["direct"]["median_us"]:>11.2f} {row["streamed"]["median_us"]:>11.2f} '
            f'{row["multipoint"]["1"]["median_us"]:>11.2f} {row["multipoint"]["2"]["median_us"]:>11.2f}'
        )


if __name__ == "__main__":
    main()
