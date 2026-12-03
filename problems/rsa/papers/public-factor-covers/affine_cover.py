"""Two deterministic factor searches using only N and fixed public formulas."""

import argparse
from dataclasses import dataclass
from math import gcd, isqrt
import sys


@dataclass(frozen=True)
class Result:
    p: int
    q: int
    method: str
    index: int


def verify(n, factor, method, index):
    if not 1 < factor < n:
        return None
    other, remainder = divmod(n, factor)
    if remainder:
        return None
    p, q = sorted((factor, other), reverse=True)
    return Result(p, q, method, index)


def weighted(n):
    """Test x=ceil(sqrt(8N)); on a square discriminant check the larger root."""
    t = 8*n
    x = isqrt(t)
    x += int(x*x < t)
    residual = x*x - t
    y = isqrt(residual)
    if y*y != residual:
        return None
    return verify(n, gcd((x+y)//2, n), "weighted", 1)


def geometric(n):
    """Scan all 49 public pairs (256^d,257^d), stopping on a verified divisor."""
    root = isqrt(n)
    aa, ab = 1, 1
    for d in range(1, 50):
        aa *= 256**2
        ab *= 256*257
        factor = aa*(root//ab) + 1
        pair = verify(n, factor, "geometric", d)
        if pair is not None:
            return pair
    return None


def recover(n, mode="both"):
    if n < 4:
        raise ValueError("expected N at least four")
    if mode not in ("both", "weighted", "geometric"):
        raise ValueError("unknown recovery mode")
    if mode in ("both", "weighted"):
        result = weighted(n)
        if result is not None or mode == "weighted":
            return result
    return geometric(n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int)
    parser.add_argument("--mode", choices=("both", "weighted", "geometric"), default="both")
    args = parser.parse_args()
    try:
        result = recover(args.N, args.mode)
    except ValueError as exc:
        parser.error(str(exc))
    if result is None:
        print(f"no factor in public cover mode={args.mode}")
    else:
        print(f"p={result.p} q={result.q} method={result.method} index={result.index}")


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    main()
