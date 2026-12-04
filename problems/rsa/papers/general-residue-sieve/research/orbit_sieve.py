"""Recover semiprime coordinates from local order differences using only the product and public settings."""
import argparse
import json
from math import gcd, isqrt
from random import Random, SystemRandom
from time import perf_counter

from collision_sieve import compact, power_samples, solve


def full_width(n):
    bound = isqrt(n)
    return isqrt(bound-1)+1


def exponent_at(i, width):
    return i if i < width else (i-width+1)*width


def coordinates(n, factor):
    p, q = sorted((factor, n//factor), reverse=True)
    if not (1 < q < p and p*q == n):
        raise ArithmeticError("witness does not split the promised input")
    h, d = (p+q)//2, (p-q)//2
    assert h*h-d*d == n
    return {"factors": [q, p], "green": [h, d], "orange": [d, h]}


def factor(n, width=None, trials=3, preconditioner=1, rng=None):
    if n < 15 or n%2 == 0 or isqrt(n)**2 == n:
        raise ValueError("supply a product of two distinct odd primes")
    if width is None:
        width = full_width(n)
    if width < 1 or trials < 1 or preconditioner < 1:
        raise ValueError("width, number of trials and preconditioner must be positive")
    rng = SystemRandom() if rng is None else rng
    attempts = []
    report = {"bits": n.bit_length(), "width": width, "max_exponent_difference": width**2,
              "preconditioner": preconditioner, "attempts": attempts}
    start = perf_counter()
    for _ in range(trials):
        a = rng.randrange(1, n)
        d = gcd(n, a)
        if d > 1:
            attempts.append({"base": a, "source": "base_gcd"})
            return {**report, **coordinates(n, d), "seconds": perf_counter()-start, "status": "factored"}
        base = pow(a, preconditioner, n)
        points = power_samples(n, base, width)
        rec = solve(n, points)
        item = {"base": a, "orbit_base": base, "distinct": rec["distinct"],
                "implicit_pairs": rec["implicit_pairs"], "status": rec["status"]}
        attempts.append(item)
        if rec["status"] == "factor":
            i, j = rec["indices"]
            exponent = abs(exponent_at(i, width)-exponent_at(j, width))
            residue = (pow(base, exponent, n)-1) % n
            d = gcd(n, residue)
            if not (0 < exponent <= width*width and d == rec["factor"]):
                raise ArithmeticError("power-index and difference certificates disagree")
            item.update(indices=[i, j], exponent=exponent, residue=residue, source="power_difference")
            return {**report, **coordinates(n, d), "seconds": perf_counter()-start, "status":"factored"}
    return {**report, "seconds": perf_counter()-start, "status":"budget_exhausted"}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("N", type=lambda t: int(t, 0))
    ap.add_argument("--width", type=int, required=True, help="use --width 0 for the full fourth-root window")
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--exponent", type=int, default=1, help="public exponent applied to each base")
    ap.add_argument("--seed", type=int, help="reproducible sampling for benchmarks")
    args = ap.parse_args()
    print(json.dumps(compact(factor(args.N, None if args.width == 0 else args.width, args.trials,
                                    args.exponent, None if args.seed is None else Random(args.seed))), indent=2))
