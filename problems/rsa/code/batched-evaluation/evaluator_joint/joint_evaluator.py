"""Bounded exact G evaluator using Hiary-style rational blocks.

Input N alone, 1 <= N <= 2**40. Computes sum of divisors <= isqrt(N).
At most two candidate weighted sums per rational block; optional adaptive
extension uses exact quadratic inequalities. No new exponent is claimed.
"""
from dataclasses import asdict, dataclass
from math import isqrt

MAX_N = 1 << 40
DIRECT_BLOCK_LIMIT = 8


@dataclass
class Stats:
    direct_tests: int = 0
    shortcut_tests: int = 0
    blocks: int = 0
    cf_steps: int = 0
    candidate_discriminants: int = 0
    candidate_square_roots: int = 0
    endpoint_square_roots: int = 0
    square_discriminants: int = 0
    integral_in_range_candidates: int = 0
    rejected_nondivisors: int = 0
    divisors_found: int = 0
    covered_integers: int = 0
    max_block_length: int = 0


def ceil_cuberoot(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid**3 >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def slope(n, u, cap, stats=None):
    num, den = n, u * u
    p0, p1, q0, q1 = 0, 1, 1, 0
    best_a, best_b = 0, 1
    while den:
        term, rem = divmod(num, den)
        a, b = term * p1 + p0, term * q1 + q0
        if stats is not None:
            stats.cf_steps += 1
        if b > cap:
            break
        best_a, best_b = a, b
        p0, p1, q0, q1 = p1, a, q1, b
        num, den = den, rem
    return best_a, best_b


def candidate_sums(n, u, a, b):
    quotient, remainder = divmod(b * n, u)
    low = a * u + quotient
    high = low + bool(remainder)
    if a * u * u >= b * n:
        return (high, high + 1)
    return (low,) if low == high else (low, high)


def quadratic_sublevel(a, height, bn, inclusive, stats=None):
    """Integer interval where a*x*x-height*x+bn is <0 or <=0."""
    delta = height * height - 4 * a * bn
    if delta < 0 or (delta == 0 and not inclusive):
        return None
    radius = isqrt(delta if inclusive else delta - 1)
    if stats is not None:
        stats.endpoint_square_roots += 1
    denominator = 2 * a
    left = -((radius - height) // denominator)
    right = (height + radius) // denominator
    return (left, right) if left <= right else None


def adaptive_endpoint(n, u, m, a, b, sums, stats=None):
    """Rightmost integer in the certified consecutive component at u."""
    outer = quadratic_sublevel(a, sums[-1] + 1, b * n, False, stats)
    assert outer is not None and outer[0] <= u <= outer[1]
    end = min(m, outer[1])
    forbidden = quadratic_sublevel(a, sums[0] - 1, b * n, True, stats)
    if forbidden is not None:
        assert not forbidden[0] <= u <= forbidden[1]
        if u < forbidden[0]:
            end = min(end, forbidden[0] - 1)
    return end


def block_hits(n, u, end, a, b, sums, stats=None):
    """Exact divisor coordinates in one block; no factor input."""
    constant = 4 * a * b * n
    denominator = 2 * a
    hits = []
    for s in sums:
        if stats is not None:
            stats.candidate_discriminants += 1
        delta = s * s - constant
        if delta < 0:
            continue
        radius = isqrt(delta)
        if stats is not None:
            stats.candidate_square_roots += 1
        if radius * radius != delta:
            continue
        if stats is not None:
            stats.square_discriminants += 1
        numerators = (s,) if radius == 0 else (s - radius, s + radius)
        for numerator in numerators:
            d, rem = divmod(numerator, denominator)
            if rem or not u <= d <= end:
                continue
            if stats is not None:
                stats.integral_in_range_candidates += 1
            if n % d:
                if stats is not None:
                    stats.rejected_nondivisors += 1
                continue
            hits.append(d)
    return hits


def joint_pointwise(n, *, adaptive=False, return_stats=False, trace=False,
                    validate_blocks=False, direct_block_limit=DIRECT_BLOCK_LIMIT):
    if not isinstance(n, int) or isinstance(n, bool) or not 1 <= n <= MAX_N:
        raise ValueError("This synthetic demonstrator requires 1 <= N <= 2^40.")
    if direct_block_limit < 0 or direct_block_limit > 8:
        raise ValueError("The small-block shortcut limit must be in [0,8].")
    m, cutoff = isqrt(n), ceil_cuberoot(n)
    direct_end = min(m, cutoff)
    result = sum(d for d in range(1, direct_end + 1) if n % d == 0)
    stats = Stats() if return_stats or trace or validate_blocks else None
    if stats is not None:
        stats.direct_tests = direct_end
        stats.covered_integers = direct_end
        stats.divisors_found = sum(n % d == 0 for d in range(1, direct_end + 1))
    traces = []
    u = direct_end + 1
    while u <= m:
        cap = u // cutoff
        length = min(cap, m - u + 1)
        if length <= direct_block_limit:
            hits = [d for d in range(u, u + length) if n % d == 0]
            result += sum(hits)
            if stats is not None:
                stats.shortcut_tests += length
                stats.covered_integers += length
                stats.divisors_found += len(hits)
            u += length
            continue
        a, b = slope(n, u, cap, stats)
        sums = candidate_sums(n, u, a, b)
        end = adaptive_endpoint(n, u, m, a, b, sums, stats) if adaptive else u + length - 1
        assert end >= u + length - 1
        hits = block_hits(n, u, end, a, b, sums, stats)
        if validate_blocks:
            assert b <= cap and abs(n * b - a * u * u) * cap <= u * u
            assert n * cap**3 <= u**3
            assert sorted(hits) == [d for d in range(u, end + 1) if n % d == 0]
            for d in range(u, end + 1):
                assert (sums[0] - 1) * d < a * d * d + b * n < (sums[-1] + 1) * d
        result += sum(hits)
        if stats is not None:
            stats.blocks += 1
            stats.covered_integers += end - u + 1
            stats.max_block_length = max(stats.max_block_length, end - u + 1)
            stats.divisors_found += len(hits)
        if trace and (hits or stats.blocks <= 3):
            traces.append({"u": u, "end": end, "Q": cap, "a": a, "b": b,
                           "S": list(sums), "hits": hits,
                           "discriminants": [s*s-4*a*b*n for s in sums]})
        u = end + 1
    if stats is not None:
        assert stats.covered_integers == m
    if return_stats or trace:
        return {"N": n, "m": m, "T": cutoff, "G": result, "adaptive": adaptive,
                "stats": asdict(stats), "trace": traces}
    return result


def direct_divisor_sum(n):
    return sum(d for d in range(1, isqrt(n) + 1) if n % d == 0)


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--eval", type=int, default=692150930777)
    parser.add_argument("--adaptive", action="store_true")
    args = parser.parse_args()
    print(json.dumps(joint_pointwise(args.eval, adaptive=args.adaptive, return_stats=True, trace=True), indent=2))
