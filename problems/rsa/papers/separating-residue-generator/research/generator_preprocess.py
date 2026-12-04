"""Public-input fifth-root preprocessing and complete Harvey-window driver.

Run beside collision_generator.py, block_sieve.py and collision_sieve.py, with
python-flint installed. Time and space can grow exponentially in the bit length.
"""
import argparse
import json
from math import gcd, isqrt, lcm

from block_sieve import factor_block
from collision_sieve import compact, levels


def floor_root(n, degree):
    """Return the integer part of n**(1/degree) using exact Newton steps."""
    if n < 0 or degree < 1:
        raise ValueError("need n >= 0 and degree >= 1")
    if degree == 1 or n < 2:
        return n
    if degree == 2:
        return isqrt(n)
    x = 1 << ((n.bit_length() + degree - 1) // degree)
    while True:
        y = ((degree - 1) * x + n // x**(degree - 1)) // degree
        if y >= x:
            return x
        x = y


def ceil_root(n, degree):
    x = floor_root(n, degree)
    return x + (x**degree < n)


def parameters(n):
    if n < 2:
        raise ValueError("N must be at least two")
    s = ceil_root(n, 5)
    return s, s


def prime_divisors(t):
    """Distinct prime divisors by trial division of a small, known order."""
    d = 2
    while d*d <= t:
        if t % d == 0:
            yield d
            while t % d == 0:
                t //= d
        d = 3 if d == 2 else d + 2
    if t > 1:
        yield t


def progression_split(n, step):
    """Find a divisor among 1 + k*step, 1 <= k <= (isqrt(n)-1)//step."""
    if n < 2 or step < 1:
        raise ValueError("need n >= 2 and a positive progression step")
    count = (isqrt(n) - 1) // step
    if count == 0:
        return None, None, count
    from flint import fmpz_mod_poly_ctx

    width = ceil_root(count, 2)
    blocks, remainder = divmod(count, width)
    ring = fmpz_mod_poly_ctx(n)
    product = levels([ring([1+k*step, 1]) for k in range(1, width+1)],
                     lambda a, b: a*b)[-1][0]
    points = [j*width*step for j in range(blocks)]
    divisors = levels([ring([-x, 1]) for x in points], lambda a, b: a*b)
    values = [product % divisors[-1][0]]
    for row in reversed(divisors[:-1]):
        values = [values[i//2] % divisor for i, divisor in enumerate(row)]

    for j, value in enumerate(values):
        if gcd(n, int(value[0])) != 1:
            for k in range(j*width+1, (j+1)*width+1):
                d = gcd(n, 1+k*step)
                if d > 1:
                    return d, 1+k*step, count
            raise ArithmeticError("block product has no nonunit leaf")
    for k in range(blocks*width+1, blocks*width+remainder+1):
        d = gcd(n, 1+k*step)
        if d > 1:
            return d, 1+k*step, count
    return None, None, count


def _factor(n, d, stage, residue, **details):
    if not 1 < d < n or gcd(n, residue) != d:
        raise ArithmeticError("invalid factor witness")
    return dict(status="factor", factor=d, cofactor=n//d, residue=residue % n, stage=stage, **details)


def refine_order(n, m):
    """Return an order > m, a factor, or a progression certificate after prepare's screen."""
    if n < 3 or m < 1:
        raise ValueError("need n >= 3 and m >= 1")
    common = 1
    target = ceil_root(n, 10)
    history = []
    while common < target:
        for x in range(2, common+2):
            d = gcd(n, x)
            if 1 < d < n:
                return _factor(n, d, "generator_base_gcd", x, base=x, refinements=history)
            if d == 1 and pow(x, common, n) != 1:
                break
        else:
            raise ArithmeticError("no base outside the root set")

        value = 1
        for order in range(1, m+1):
            value = value*x % n
            if value == 1:
                break
        else:
            return dict(status="ready", stage="high_order", alpha=x,
                        order_exceeds=m, common=common, refinements=history)

        for prime in prime_divisors(order):
            residue = pow(x, order//prime, n) - 1
            d = gcd(n, residue)
            if d != 1:
                return _factor(n, d, "local_order_gcd", residue, base=x, order=order,
                               dropped_prime=prime, refinements=history)
        common = lcm(common, order)
        history.append(dict(base=x, order=order, common=common))

    d, residue, count = progression_split(n, common)
    details = dict(common=common, candidate_count=count, refinements=history)
    if d is not None:
        return _factor(n, d, "common_order_progression", residue, **details)
    return dict(status="prime", stage="common_order_progression", **details)


def prepare(n, r, m):
    """Establish prime/semiprime shape, Lehman interval and high-order base."""
    if n < 2 or r < 1 or m < 1:
        raise ValueError("need n >= 2, r >= 1 and m >= 1")
    if n == 2:
        return dict(status="prime", stage="even")
    if n % 2 == 0:
        return _factor(n, 2, "even", 2)
    root = isqrt(n)
    if root*root == n:
        return _factor(n, root, "square", root)

    cutoff = max(floor_root(n, 3), ceil_root((n + r - 1)//r, 2))
    width = ceil_root(cutoff, 2)
    screen = factor_block(n, width)
    screen_details = dict(screen_cutoff=cutoff, screen_width=screen["width"])
    if screen["status"] == "factor":
        return _factor(n, screen["factor"], "small_factor_block", screen["witness"], **screen_details)
    if screen["status"] == "prime":
        return dict(status="prime", stage="small_factor_block", **screen_details)
    if screen["status"] != "bounded_miss":
        raise ArithmeticError("unexpected small-factor screen result")
    return dict(**refine_order(n, m), **screen_details)


def generate(n, *, route=False, primitive=False, balanced_first=False):
    """From N alone return a verified proper factor, or certify that N is prime."""
    from collision_generator import harvey_window

    r, m = parameters(n)
    preprocessing = prepare(n, r, m)
    if preprocessing["status"] != "ready":
        return dict(**preprocessing, r=r, m=m)
    primitive = primitive or balanced_first
    args = dict(base=preprocessing["alpha"], route=route, primitive=primitive)
    if primitive:
        args["factor_floor"] = preprocessing["screen_width"]**2 + 1
    phases = []
    split_at = isqrt(2*r)
    if balanced_first and split_at < r:
        for limits in ((1, split_at), (split_at+1, r)):
            run = harvey_window(n, r, m, denominator_range=limits, **args)
            phases.append(dict(denominator_range=list(limits), **run))
            if run["status"] != "no_factor":
                break
        details = dict(phases=phases)
        complete_miss = len(phases) == 2 and all(phase["status"] == "no_factor" for phase in phases)
    else:
        run = harvey_window(n, r, m, **args)
        details = dict(window=run)
        complete_miss = run["status"] == "no_factor" and run["full_window"]
    if run["status"] == "factor":
        return _factor(n, run["factor"], "harvey_window", run["residue"], r=r, m=m,
                       preprocessing=preprocessing, **details)
    if complete_miss:
        return dict(status="prime", stage="harvey_window", r=r, m=m,
                    preprocessing=preprocessing, **details)
    raise ArithmeticError("unexpected status from the complete certified window: " + run["status"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=lambda s: int(s, 0))
    parser.add_argument("--primitive", action="store_true")
    parser.add_argument("--balanced-first", action="store_true")
    args = parser.parse_args()
    print(json.dumps(compact(generate(args.N, primitive=args.primitive, balanced_first=args.balanced_first)), indent=2))
