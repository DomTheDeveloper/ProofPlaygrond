"""Reproduce balanced 4,096-bit positive and negative controls for public_sparse.py."""

import argparse
import math
from pathlib import Path
import re
import subprocess
import sys
from time import perf_counter


def dense_cofactor(offset, flip=False):
    coefficient = sum(1 << k for k in range(1024) if k % 9 <= 4 or k % 19 == 0)
    coefficient |= 7 << 1021
    if flip:
        coefficient ^= 1 << 1018
    return ((coefficient + offset) << 1024) + 1


def proth_proof(n, witness):
    """Every prime divisor of n is 1 modulo its full 2-part of n-1."""
    twos = (n-1) & (1-n)
    return (twos > math.isqrt(n) and pow(witness, (n-1)//2, n) == n-1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=["positive", "negative"])
    parser.add_argument("--binary", type=Path, default=Path(__file__).with_name("block_sieve"))
    args = parser.parse_args()
    anchor = (3 << 2046) + 1
    p = dense_cofactor(2568)
    q, witness = ((anchor + (1 << 1559) + (1 << 1916), 5) if args.case == "positive"
                  else (dense_cofactor(382, flip=True), 7))
    n = p*q
    if (n.bit_length() != 4096 or p.bit_length() != 2048 or q.bit_length() != 2048
            or not (proth_proof(p, 7) and proth_proof(q, witness))):
        raise ArithmeticError("control prime certificate or bit width failed")
    if abs(p-q).bit_length() < 2000:
        raise ArithmeticError("control lost its wide factor separation")
    # Every generated leaf is at most C + 2*2^2046 < 2*min(p,q).
    # A nonunit leaf must therefore equal p or q. Its excess over C has
    # at most two one-bits, even when the same bit was used twice.
    if anchor + (2 << 2046) >= 2 * min(p, q):
        raise ArithmeticError("upper bound on the leaf range failed")
    if args.case == "negative" and not all(
            r >= anchor and (r-anchor).bit_count() > 2 for r in (p, q)):
        raise ArithmeticError("negative-case coverage certificate failed")
    start = perf_counter()
    result = subprocess.run([sys.executable, str(Path(__file__).with_name("public_sparse.py")),
                             str(n), "2", "--binary", str(args.binary.resolve())],
                            capture_output=True, text=True, check=True)
    elapsed = perf_counter() - start
    if args.case == "positive":
        pair = re.match(r"p=(\d+) q=(\d+) (.*)", result.stdout.strip())
        if pair is None or sorted(map(int, pair.groups()[:2])) != sorted((p, q)):
            raise ArithmeticError("positive control failed")
        summary = pair.group(3)
    else:
        prefix = "no factor in public cover "
        if not result.stdout.startswith(prefix):
            raise ArithmeticError("negative control failed")
        summary = result.stdout[len(prefix):].strip()
    print(f"case={args.case} bits={n.bit_length()} gap_bits={abs(p-q).bit_length()} "
          f"N_only=true {summary} wall_seconds={elapsed:.6f}")
    if sys.platform.startswith("linux"):
        import resource
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(f"largest_child_peak_kib={peak}")


if __name__ == "__main__":
    main()
