#!/usr/bin/env python3
"""Exact bounded weighted hyperbola evaluator, with proof and self-checks.

OBJECT COMPUTED
===============
    W_m(X) = sum(n * floor(X/n) for 1 <= n <= m),  0 <= m <= floor(sqrt(X)).

The public evaluator accepts 0 <= X <= 2**40. This is an educational, bounded
implementation of a derived weighted extension of the rational-line method in
D. H. J. Polymath, "Deterministic methods to find primes", section 2.1,
https://arxiv.org/abs/1009.3956 . The paper states the unweighted result. The
weighted extension and its bookkeeping are proved below; no claim of novelty
is made. This module needs X and m only, and never calls a factoring routine.

THEOREM AND COST MODEL
=====================
For integer X >= 1, W_m(X), m <= floor(sqrt(X)), can be evaluated exactly in
X**(1/3) * polylog(X) bit operations by the algorithm below. The number of
rational blocks is O(X**(1/3) log X); each costs polylog(X) bit operations.
The practical speed of this Python implementation is a separate empirical
question. The implementation deliberately caps its input at 2**40.

PROOF: EUCLIDEAN FLOOR MOMENTS
============================
Let y_i=floor((a*i+b)/d), 0<=i<n, and let
    F=sum(y_i), G=sum(i*y_i), H=sum(y_i*y_i).
Write a=A*d+a0, b=B*d+b0, with 0<=a0,b0<d. If F0,G0,H0 are the moments for
the normalized coefficients a0,b0, then, writing S1=n(n-1)/2 and
S2=n(n-1)(2n-1)/6,
    F = A*S1+B*n+F0,
    G = A*S2+B*S1+G0,
    H = A*A*S2+2*A*B*S1+B*B*n+2*A*G0+2*B*F0+H0.
These formulas remain valid for negative a and b by Euclidean division.

For a0=0 all three normalized moments vanish. Otherwise put
    Y=floor((a0*(n-1)+b0)/d),
    z_j=floor((d*(j+1)-b0-1)/a0), 0<=j<Y.
The condition y_i>=j+1 is exactly i>=z_j+1. Counting these levels gives
    F0=(n-1)*Y-F',
    G0=Y*S1-(H'+F')/2,
    H0=(n-1)*Y*Y-2*G'-F',
where F',G',H' are the moments of z_j. The identity for H follows from
y*y=sum(2*j+1 for j in range(y)). The recursive denominator is a0; after
normalization the next remainder is d mod a0. Thus the denominators follow
Euclid's algorithm and there are O(log d) recursive levels.

PROOF: EXACT RATIONAL BLOCKS
===========================
Put T=ceil(cuberoot(X)). Evaluate n<=T directly. Cover the rest by intervals
[A,2*A), starting at A=T+1, and consecutive blocks n=u+t, 0<=t<L<=Q,
where Q=floor(A/T). Since u>=A and T**3>=X,
    X*Q**2/u**3 <= 1/Q.
Continued fractions give coprime a,q with 1<=q<=Q and
    abs(X/u**2-a/q) <= 1/(q*Q).
The exact expansion is
    X/(u+t) = X/u-a*t/q+R(t),
    R(t)=(a/q-X/u**2)*t + X*t*t/(u*u*(u+t)).
For 0<=t<Q, -1/q<=R(t)<=2/q. Consequently the true floor and the rational
line floor can disagree only when the line is within 2/q of an integer.
Because multiplication by a permutes residues modulo q, these are at most
five residue classes. They can be enumerated without scanning q residues:
take the integers j in [q*X/u-2,q*X/u+2], then solve a*r=j modulo q.
When q=1 there is only the residue r=0.

The weighted rational-line baseline is u*F+G, with
    (n,d,a,b)=(L,u*q,-a*u,q*X)
in the floor-moment routine. For an exceptional residue, t=r+q*j, put
    v=u+r, k=floor(X/u-a*r/q),
    g(j)=X/(v+q*j)+a*j-k.
The true-minus-line floor correction is delta(j)=floor(g(j)). Moreover,
-1<=g(j)<3 and
    g(j+1)-g(j)=a-X*q/((v+q*j)*(v+q*(j+1)))
is increasing. Thus the sequence is convex. Its minimum and each of the
three strict sublevel intervals g(j)<h, h=0,1,2, can be found with O(log X)
binary-search comparisons. Every comparison is exact integer arithmetic:
    g(j)<h iff X+(a*j-k-h)*(v+q*j)<0.
Finally
    delta(j)=2-1[g(j)<0]-1[g(j)<1]-1[g(j)<2].
So each weighted correction is a sum of at most four arithmetic-progression
moments. For a progression of at most eight terms the implementation simply
checks those terms; this constant-size shortcut has the same complexity.

Each dyadic interval has O(A/Q)=O(T) blocks. There are O(log X) intervals.
All parameters, sums and products have O(log X) bits, and continued fractions,
floor moments and binary searches use polynomially many operations in log X.
Together with O(T) direct terms this proves the stated bit-complexity bound.
There is no rounding assumption, hidden divisor input, or unresolved block
correction in this proof.

USE IN A POINTWISE DIFFERENCE
============================
For fixed m, W_m(N)-W_m(N-1)=sum(n for n<=m if n divides N). Keep m fixed.
If m=floor(sqrt(N)) exceeds floor(sqrt(N-1)), handle that one endpoint
separately. That issue arises only when N is a perfect square. A cube-root
bound is exponential in the bit length of N, and is not a polynomial-time
factoring result or an improvement on established deterministic factoring
bounds.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
from math import isqrt
from random import Random
from statistics import median
from time import perf_counter
import json


MAX_X = 1 << 40


@dataclass
class EvaluationStats:
    direct_terms: int = 0
    rational_blocks: int = 0
    cf_steps: int = 0
    moment_calls: int = 0
    max_moment_depth: int = 0
    exceptional_residues: int = 0
    direct_exception_terms: int = 0
    correction_intervals: int = 0
    binary_comparisons: int = 0


def _check_domain(x: int, m: int | None) -> int:
    if not isinstance(x, int) or isinstance(x, bool) or not 0 <= x <= MAX_X:
        raise ValueError(f"X must be an integer in [0, {MAX_X}]")
    if m is None:
        return isqrt(x)
    if not isinstance(m, int) or isinstance(m, bool) or not 0 <= m <= isqrt(x):
        raise ValueError("m must be an integer in [0, floor(sqrt(X))]")
    return m


def ceil_cuberoot(x: int) -> int:
    """Return the exact least nonnegative t with t**3 >= x."""
    if x < 0:
        raise ValueError("x must be nonnegative")
    if x < 2:
        return x
    lo, hi = 0, 1 << ((x.bit_length() + 2) // 3)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid >= x:
            hi = mid
        else:
            lo = mid + 1
    return lo


def floor_moments(
    n: int, d: int, a: int, b: int,
    stats: EvaluationStats | None = None, _depth: int = 0,
) -> tuple[int, int, int]:
    """Return sum(y), sum(i*y), sum(y*y) for y=floor((a*i+b)/d).

    This exact Euclidean recurrence accepts signed a,b, n>=0 and d>=1.
    The full proof is in the module docstring.
    """
    if n < 0 or d <= 0:
        raise ValueError("floor moments require n>=0 and d>=1")
    if stats is not None:
        stats.moment_calls += 1
        stats.max_moment_depth = max(stats.max_moment_depth, _depth)
    if n == 0:
        return 0, 0, 0
    s1 = n * (n - 1) // 2
    s2 = n * (n - 1) * (2 * n - 1) // 6
    qa, aa = divmod(a, d)
    qb, bb = divmod(b, d)
    if aa == 0:
        f0 = g0 = h0 = 0
    else:
        y = (aa * (n - 1) + bb) // d
        fp, gp, hp = floor_moments(y, aa, d, d - bb - 1, stats, _depth + 1)
        f0 = (n - 1) * y - fp
        g0 = y * s1 - (hp + fp) // 2
        h0 = (n - 1) * y * y - 2 * gp - fp
    return (
        qa * s1 + qb * n + f0,
        qa * s2 + qb * s1 + g0,
        qa * qa * s2 + 2 * qa * qb * s1 + qb * qb * n
        + 2 * qa * g0 + 2 * qb * f0 + h0,
    )


def _slope_approximation(x: int, u: int, cap: int, stats: EvaluationStats) -> tuple[int, int]:
    """Last continued-fraction convergent to x/u**2 with denominator<=cap."""
    num, den = x, u * u
    pm2, pm1, qm2, qm1 = 0, 1, 1, 0
    best_a, best_q = 0, 1
    while den:
        term, remainder = divmod(num, den)
        pa, pq = term * pm1 + pm2, term * qm1 + qm2
        stats.cf_steps += 1
        if pq > cap:
            break
        best_a, best_q = pa, pq
        pm2, pm1, qm2, qm1 = pm1, pa, qm1, pq
        num, den = den, remainder
    return best_a, best_q


def _ap_weight(v: int, q: int, left: int, right: int) -> int:
    """Sum(v+q*j, left<=j<=right), including the empty-interval case."""
    if right < left:
        return 0
    count = right - left + 1
    return count * v + q * (left + right) * count // 2


def _correction_intervals(
    x: int, v: int, q: int, a: int, k: int, count: int,
    stats: EvaluationStats,
) -> int:
    """Weighted exact floor correction for one exceptional residue class."""
    if count <= 8:
        result = 0
        for j in range(count):
            n = v + q * j
            result += n * (x // n - (k - a * j))
        stats.direct_exception_terms += count
        return result

    # First nonnegative consecutive difference, or the last index if all
    # differences are negative. This is a discrete minimizer of convex g.
    lo, hi = 0, count - 1
    while lo < hi:
        mid = (lo + hi) // 2
        z = v + q * mid
        stats.binary_comparisons += 1
        if a * z * (z + q) >= x * q:
            hi = mid
        else:
            lo = mid + 1
    minimum = lo

    def below(j: int, level: int) -> bool:
        stats.binary_comparisons += 1
        return x + (a * j - k - level) * (v + q * j) < 0

    result = 2 * _ap_weight(v, q, 0, count - 1)
    for level in (0, 1, 2):
        if not below(minimum, level):
            continue
        lo, hi = 0, minimum
        while lo < hi:
            mid = (lo + hi) // 2
            if below(mid, level):
                hi = mid
            else:
                lo = mid + 1
        left = lo
        lo, hi = minimum, count - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if below(mid, level):
                lo = mid
            else:
                hi = mid - 1
        right = lo
        result -= _ap_weight(v, q, left, right)
        stats.correction_intervals += 1
    return result


def _weighted_block(
    x: int, u: int, length: int, cap: int,
    stats: EvaluationStats, validate: bool = False,
) -> int:
    a, q = _slope_approximation(x, u, cap, stats)
    if validate:
        assert 1 <= q <= cap
        assert 0 < length <= cap
        assert x * cap**3 <= u**3
        assert abs(x * q - a * u * u) * cap <= u * u
    stats.rational_blocks += 1
    f, g, _ = floor_moments(length, u * q, -a * u, q * x, stats)
    result = u * f + g
    if q == 1:
        residues = {0}
    else:
        low = -((-(q * x - 2 * u)) // u)
        high = (q * x + 2 * u) // u
        inverse = pow(a, -1, q)
        residues = {(inverse * j) % q for j in range(low, high + 1)}
    if validate:
        assert len(residues) <= 5
    for r in residues:
        if r >= length:
            continue
        stats.exceptional_residues += 1
        count = (length - 1 - r) // q + 1
        k = (q * x - a * u * r) // (u * q)
        result += _correction_intervals(x, u + r, q, a, k, count, stats)
    if validate:
        expected = sum(n * (x // n) for n in range(u, u + length))
        assert result == expected, (x, u, length, cap, a, q, result, expected)
    return result


def weighted_floor_sum(
    x: int, m: int | None = None, *, return_stats: bool = False,
    validate_blocks: bool = False,
) -> int | tuple[int, EvaluationStats]:
    """Compute W_m(X) exactly on the bounded domain documented above.

    validate_blocks=True independently sums every rational block and checks
    its approximation hypotheses. It is a correctness diagnostic, not part
    of the asymptotic evaluator, and must be False for timing comparisons.
    """
    m = _check_domain(x, m)
    stats = EvaluationStats()
    if m == 0:
        return (0, stats) if return_stats else 0
    t = ceil_cuberoot(x)
    direct_end = min(m, t)
    result = sum(n * (x // n) for n in range(1, direct_end + 1))
    stats.direct_terms = direct_end
    a = direct_end + 1
    while a <= m:
        end = min(m + 1, 2 * a)
        cap = a // t
        u = a
        while u < end:
            length = min(cap, end - u)
            result += _weighted_block(x, u, length, cap, stats, validate_blocks)
            u += length
        a = end
    return (result, stats) if return_stats else result


def weighted_floor_direct(x: int, m: int | None = None) -> int:
    """Independent direct definition, for bounded comparisons."""
    m = _check_domain(x, m)
    return sum(n * (x // n) for n in range(1, m + 1))


def self_test() -> dict[str, object]:
    """Deterministic checks of the recurrence, full evaluator and edge cases."""
    rng = Random(90210)
    moment_cases = 10000
    for _ in range(moment_cases):
        n, d = rng.randrange(101), rng.randrange(1, 101)
        a, b = rng.randrange(-300, 301), rng.randrange(-300, 301)
        ys = [(a * i + b) // d for i in range(n)]
        expected = sum(ys), sum(i * y for i, y in enumerate(ys)), sum(y * y for y in ys)
        assert floor_moments(n, d, a, b) == expected

    checked_values = 0
    aggregate = EvaluationStats()
    samples: list[tuple[int, int]] = [(x, isqrt(x)) for x in range(1000)]
    samples += [(x := rng.randrange(1 << 25), rng.randrange(isqrt(x) + 1)) for _ in range(250)]
    for k in (10, 100, 1000, 10000, 100000, 1 << 20):
        for delta in (-1, 0, 1):
            x = k * k + delta
            if 0 <= x <= MAX_X:
                samples.append((x, isqrt(x)))
    samples += [(MAX_X - 1, isqrt(MAX_X - 1)), (MAX_X, isqrt(MAX_X))]
    for x, m in samples:
        got, stats = weighted_floor_sum(x, m, return_stats=True, validate_blocks=True)
        assert got == weighted_floor_direct(x, m), (x, m, got)
        checked_values += 1
        for name, value in asdict(stats).items():
            if name == "max_moment_depth":
                setattr(aggregate, name, max(getattr(aggregate, name), value))
            else:
                setattr(aggregate, name, getattr(aggregate, name) + value)
    assert aggregate.rational_blocks > 0
    assert aggregate.correction_intervals > 0
    assert aggregate.binary_comparisons > 0
    for bad_x, bad_m in ((-1, None), (MAX_X + 1, None), (10, 4), (10, -1)):
        try:
            weighted_floor_sum(bad_x, bad_m)
        except ValueError:
            pass
        else:
            raise AssertionError("domain limit was not enforced")
    return {
        "status": "passed", "seed": 90210, "floor_moment_cases": moment_cases,
        "weighted_values": checked_values, "aggregate_stats": asdict(aggregate),
    }


def benchmark(repeats: int = 3) -> list[dict[str, object]]:
    """Measure exact implementations; no forecast or factor input is used."""
    if repeats < 1:
        raise ValueError("repeats must be positive")
    rows = []
    for x in ((1 << 20) - 33, (1 << 28) - 57, (1 << 34) - 41, (1 << 40) - 87):
        expected = weighted_floor_direct(x)
        result, stats = weighted_floor_sum(x, return_stats=True)
        assert result == expected
        direct_times, block_times = [], []
        for _ in range(repeats):
            start = perf_counter()
            assert weighted_floor_direct(x) == expected
            direct_times.append(perf_counter() - start)
            start = perf_counter()
            assert weighted_floor_sum(x) == expected
            block_times.append(perf_counter() - start)
        direct_s, block_s = median(direct_times), median(block_times)
        rows.append({
            "X": x, "bits": x.bit_length(), "m": isqrt(x), "W": expected,
            "repeats": repeats, "direct_median_seconds": direct_s,
            "block_median_seconds": block_s, "direct_over_block_speedup": direct_s / block_s,
            "stats": asdict(stats),
        })
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--benchmark", action="store_true")
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--x", type=int)
    parser.add_argument("--m", type=int)
    args = parser.parse_args()
    output: dict[str, object] = {}
    if args.self_test:
        output["self_test"] = self_test()
    if args.benchmark:
        output["benchmark"] = benchmark(args.repeats)
    if args.x is not None:
        value, stats = weighted_floor_sum(args.x, args.m, return_stats=True)
        output["evaluation"] = {"X": args.x, "m": isqrt(args.x) if args.m is None else args.m,
                                "W": value, "stats": asdict(stats)}
    if not output:
        parser.print_help()
    else:
        print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
