"""Search the public binary offset family for a proper divisor of an odd integer.

Build the companion GMP evaluator as directed in README.md. The solver takes the
integer and a support budget. All digit positions and offsets are computed here.
"""

import argparse
import itertools
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import perf_counter


def offsets(weights, budget):
    for size in range(min(budget, len(weights)) + 1):
        for selected in itertools.combinations(weights, size):
            yield sum(selected)


def offset_count(positions, budget):
    return sum(math.comb(positions, size)
               for size in range(min(positions, budget) + 1))


def write_offsets(path, anchor, weights, budget):
    with path.open("w", encoding="ascii") as output:
        for weight in offsets(weights, budget):
            output.write(f"{anchor + weight}\n")


def solve(n, h, binary):
    if n < 16 or n % 2 == 0:
        raise ValueError("expected an odd N of at least 17")
    if h < 0:
        raise ValueError("the support budget must be nonnegative")
    width = (n.bit_length() + 1) // 2
    anchor = 1 + (3 << (width - 2))
    weights = [1 << i for i in range(1, width - 1)]
    left_budget, right_budget = h // 2, (h + 1) // 2
    rows = offset_count(len(weights), left_budget)
    columns = offset_count(len(weights), right_budget)
    if anchor + 2*sum(weights) >= n:
        raise ArithmeticError("invalid public range")
    with tempfile.TemporaryDirectory() as tmp:
        a, b = Path(tmp) / "rows", Path(tmp) / "columns"
        write_offsets(a, anchor, weights, left_budget)
        write_offsets(b, 0, weights, right_budget)
        result = subprocess.run([str(Path(binary).resolve()), "--sumset", str(n), str(a), str(b)],
                                capture_output=True, text=True, check=True)
    if result.stdout.startswith("no factor in sumset "):
        p = q = None
    else:
        pair = re.match(r"p=(\d+) q=(\d+) ", result.stdout)
        if pair is None:
            raise RuntimeError("unexpected evaluator output")
        p, q = map(int, pair.groups())
        if not (1 < q <= p < n and p*q == n):
            raise ArithmeticError("factor verification failed")
    metrics = re.search(r"rows=(\d+) columns=(\d+) column_gcds=(\d+) leaf_gcds=(\d+)",
                        result.stdout)
    if metrics is None:
        raise RuntimeError("missing evaluator counters")
    observed_rows, observed_columns, column_gcds, leaf_gcds = map(int, metrics.groups())
    if (observed_rows, observed_columns) != (rows, columns):
        raise ArithmeticError("evaluator dimensions differ from the generated cover")
    return p, q, rows, columns, column_gcds, leaf_gcds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int)
    parser.add_argument("h", nargs="?", type=int, default=2)
    parser.add_argument("--binary", type=Path, default=Path(__file__).with_name("block_sieve"))
    args = parser.parse_args()
    start = perf_counter()
    try:
        p, q, rows, columns, probes, leaves = solve(args.N, args.h, args.binary)
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(2, f"{exc}\n")
    output = "no factor in public cover" if p is None else f"p={p} q={q}"
    print(f"{output} rows={rows} columns={columns} column_gcds={probes} "
          f"leaf_gcds={leaves} total_seconds={perf_counter() - start:.6f}")


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    main()
