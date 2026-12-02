#!/usr/bin/env python3
"""Exact integer parameter schedules. By Dom the Developer.

This constructs budget parameters for the declared model, not factors of N.
It minimizes a common cap on four modeled terms, not their sum.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
from fractions import Fraction
import json


def require_integers(*values: int) -> None:
    if not all(type(value) is int for value in values):
        raise ValueError("all integer inputs must have exact int type")


def floor_nth_root(n: int, degree: int) -> int:
    """Return r with r**degree <= n < (r+1)**degree, using integers."""
    require_integers(n, degree)
    if n < 0 or degree < 1:
        raise ValueError("n must be nonnegative and degree positive")
    if n < 2 or degree == 1:
        return n
    bits = n.bit_length()
    if degree >= bits:
        return 1
    low = 1 << ((bits - 1) // degree)
    high = 1 << ((bits + degree - 1) // degree)
    while high - low > 1:
        middle = (low + high) // 2
        if middle**degree <= n:
            low = middle
        else:
            high = middle
    return low


def ceil_nth_root(n: int, degree: int) -> int:
    root = floor_nth_root(n, degree)
    return root + (root**degree < n)


def capacity(budget: int, u: int, v: int) -> int:
    """Largest N admitted by common budget t for theta=u/v."""
    require_integers(budget, u, v)
    if budget < 0 or u < 1 or v < 1:
        raise ValueError("budget must be nonnegative; u and v positive")
    return budget**4 * floor_nth_root(budget**v, u)


def feasible(n: int, u: int, v: int, r: int, baby: int, budget: int) -> bool:
    """Check the original four inequalities on positive integer inputs."""
    if not all(type(value) is int for value in (n, u, v, r, baby, budget)):
        return False
    if min(n, u, v, r, baby, budget) < 1:
        return False
    return (n <= budget**4 * r and r**u <= budget**v
            and baby <= budget and n <= budget**2 * baby**2 * r)


@dataclass(frozen=True)
class Schedule:
    n: int
    u: int
    v: int
    budget: int
    r: int
    baby: int
    previous_r: int

    @property
    def maximum_n(self) -> int:
        return self.budget**4 * self.r

    @property
    def previous_maximum_n(self) -> int:
        return (self.budget - 1)**4 * self.previous_r

    def as_dict(self) -> dict:
        result = asdict(self)
        result.update(maximum_n=self.maximum_n,
                      previous_maximum_n=self.previous_maximum_n,
                      certificate_valid=verify_certificate(self))
        return result


def verify_certificate(s: Schedule) -> bool:
    """Check feasibility/minimality with powers alone, without root search."""
    if not all(type(value) is int for value in asdict(s).values()):
        return False
    if min(s.n, s.u, s.v, s.r, s.baby, s.budget) < 1 or s.previous_r < 0:
        return False
    previous = s.budget - 1
    return (
        s.baby == s.budget
        and s.r**s.u <= s.budget**s.v < (s.r + 1)**s.u
        and s.previous_r**s.u <= previous**s.v < (s.previous_r + 1)**s.u
        and feasible(s.n, s.u, s.v, s.r, s.baby, s.budget)
        and s.previous_maximum_n < s.n <= s.maximum_n
    )


def construct(n: int, theta: Fraction | str = Fraction(1, 2)) -> Schedule:
    """Construct the exact minimum common budget for the integer model.

    This model allows all positive rational theta. The original factoring
    proposition assumes 0 < theta <= 1 and requires a complete family procedure.
    """
    if type(n) is not int or n < 1:
        raise ValueError("N must be a positive integer")
    if not isinstance(theta, (Fraction, str)):
        raise ValueError("theta must be a Fraction or rational string")
    theta = Fraction(theta)
    if theta <= 0:
        raise ValueError("theta must be positive")
    u, v = theta.numerator, theta.denominator
    lower = ceil_nth_root(n**u, 4 * u + v)
    low, high = lower - 1, lower
    while capacity(high, u, v) < n:
        low, high = high, 2 * high
    while high - low > 1:
        middle = (low + high) // 2
        if capacity(middle, u, v) >= n:
            high = middle
        else:
            low = middle
    r = floor_nth_root(high**v, u)
    previous_r = floor_nth_root((high - 1)**v, u)
    result = Schedule(n, u, v, high, r, high, previous_r)
    if not verify_certificate(result):
        raise AssertionError("constructed schedule failed its certificate")
    return result


def term_caps(n: int, u: int, v: int, r: int, baby: int) -> tuple[int, ...]:
    """Exact integer ceilings of the four modeled terms, not timing estimates."""
    require_integers(n, u, v, r, baby)
    if min(n, u, v, r, baby) < 1:
        raise ValueError("all model inputs must be positive")
    trial = ceil_nth_root((n + r - 1) // r, 4)
    compressed = ceil_nth_root(r**u, v)
    divisor = baby**2 * r
    collision = ceil_nth_root((n + divisor - 1) // divisor, 2)
    return trial, compressed, baby, collision


def construct_sum(n: int) -> dict:
    """Rounded sharp-constant family for theta=1/2, not an integer-sum optimizer.

    The exact family N=144*k**6 has four costs (2k,3k,2k,2k).
    Rounding k upward gives sum of integer term ceilings <= 9*k for any N.
    """
    require_integers(n)
    if n < 1:
        raise ValueError("N must be a positive integer")
    k = ceil_nth_root((n + 143) // 144, 6)
    r, baby = 9 * k**2, 2 * k
    caps = term_caps(n, 1, 2, r, baby)
    if not (144 * (k - 1)**6 < n <= 144 * k**6
            and all(value <= bound for value, bound in zip(caps, (2*k, 3*k, 2*k, 2*k)))
            and sum(caps) <= 9 * k):
        raise AssertionError("rounded sum construction failed its certificate")
    return {"n": n, "u": 1, "v": 2, "k": k, "r": r, "baby": baby,
            "term_caps": caps, "sum_of_term_caps": sum(caps), "sum_budget": 9*k,
            "previous_family_capacity": 144*(k-1)**6,
            "family_capacity": 144*k**6, "certificate_valid": True}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int, help="positive integer model size")
    parser.add_argument("--theta", default="1/2", help="positive rational, e.g. 2/3")
    parser.add_argument("--objective", choices=("cap", "sum"), default="cap")
    args = parser.parse_args()
    try:
        if args.objective == "sum":
            if Fraction(args.theta) != Fraction(1, 2):
                parser.error("the sharp sum construction is for theta=1/2")
            output = construct_sum(args.N)
        else:
            result = construct(args.N, args.theta)
            output = result.as_dict()
            output["term_caps"] = term_caps(result.n, result.u, result.v, result.r, result.baby)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    output["scope"] = "Exact parameter construction for a cost model; no factors computed."
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
