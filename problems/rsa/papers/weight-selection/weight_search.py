"""Select and verify weighted-midpoint candidates using only public integers."""
import argparse
import sys
from dataclasses import asdict, dataclass
from functools import lru_cache
from json import dumps
from math import gcd, isqrt


def ceiling_root(t):
    return 1 + isqrt(t-1) if t else 0


def _pair(n, divisor):
    if 1 < divisor < n and n % divisor == 0:
        return tuple(sorted((divisor, n//divisor), reverse=True))
    return None


def _from_square(n, x, residual):
    y = isqrt(residual)
    if y*y != residual or (x+y) % 2:
        return None
    return _pair(n, gcd((x+y)//2, n))


def checkpoint(n, m, offset=0):
    """One raw integer checkpoint, preceded by the public multiplier gcd."""
    if n < 2 or m < 1 or offset < 0:
        raise ValueError("expected N >= 2, positive multiplier and nonnegative offset")
    early = _pair(n, gcd(n,m))
    if early:
        return early
    t = 4*m*n
    x = ceiling_root(t) + offset
    return _from_square(n, x, x*x-t)


def anchor_parameters(n):
    if n < 4:
        raise ValueError("expected N >= 4")
    k = n.bit_length()
    q_anchor = (1 << ((k-1)//2)) if k%2 else (3 << (k//2-2))
    a = 1 << ((q_anchor.bit_length()-1)//3)
    q_squared = q_anchor*q_anchor
    b = (2*a*n+q_squared)//(2*q_squared)
    return q_anchor, a, b


def anchored(n):
    _,a,b = anchor_parameters(n)
    return checkpoint(n,a*b)


def shell_weight(n):
    if n < 2:
        raise ValueError("expected N >= 2")
    a = isqrt(isqrt(n//25))
    return a*(a+1)


def shell(n):
    m = shell_weight(n)
    return checkpoint(n,m) if m else None


@lru_cache(maxsize=None)
def square_residues(modulus):
    return frozenset(i*i % modulus for i in range(modulus))


@dataclass
class Scan:
    pair: tuple | None = None
    multiplier: int | None = None
    offset: int | None = None
    gcd_prechecks: int = 0
    visited: int = 0
    rejected: int = 0
    square_tests: int = 0


def menu(n, cap, count, use_gate=True):
    """Inspect offsets in increasing order; exhaust all multipliers at each offset."""
    if n < 2 or cap < 1 or count < 1:
        raise ValueError("expected N >= 2 and a positive cap and count")
    result = Scan()
    starts = []
    for m in range(1,cap+1):
        result.gcd_prechecks += 1
        early = _pair(n,gcd(m,n))
        if early:
            result.pair, result.multiplier = early,m
            return result
        t = 4*m*n
        x = ceiling_root(t)
        starts.append((m,x,x*x-t))
    modulus = 64*3*5*7
    allowed = square_residues(modulus) if use_gate else None
    for j in range(count):
        for m,start,initial in starts:
            x = start+j
            residual = initial+j*(start+x)
            result.visited += 1
            if allowed is not None and residual % modulus not in allowed:
                result.rejected += 1
                continue
            result.square_tests += 1
            pair = _from_square(n,x,residual)
            if pair:
                result.pair, result.multiplier, result.offset = pair,m,j
                return result
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("N", type=int)
    cli.add_argument("--method", choices=("anchor","shell","menu"), default="anchor")
    cli.add_argument("--cap", type=int, help="largest multiplier for a menu scan")
    cli.add_argument("--count", type=int, help="number of checkpoints per multiplier in a menu scan")
    cli.add_argument("--no-gate", action="store_true", help="omit the modular filters in a menu scan")
    args = cli.parse_args()
    if args.N < 4:
        cli.error("N must be at least four")
    if args.method != "menu" and any((args.cap is not None,args.count is not None,args.no_gate)):
        cli.error("--cap, --count and --no-gate apply to menu scans")
    if args.method == "anchor":
        q_anchor,a,b = anchor_parameters(args.N)
        data = dict(Q=q_anchor,a=a,b=b,multiplier=a*b,pair=anchored(args.N))
    elif args.method == "shell":
        data = dict(multiplier=shell_weight(args.N),pair=shell(args.N))
    else:
        cap = args.cap if args.cap is not None else 64
        count = args.count if args.count is not None else 1
        if cap < 1 or count < 1:
            cli.error("--cap and --count must be positive")
        data = asdict(menu(args.N,cap,count,not args.no_gate))
    print(dumps(data))


if __name__ == "__main__":
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    main()
