#!/usr/bin/env python3
"""Bounded exact checks of two-moment sign-count feasibility.

All exercised supports are explicitly supplied rational synthetic examples.
There is no hidden-coordinate evaluator, factor-recovery routine, target
interface, or network operation. Standard-library Python only.
"""

from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib
import json
import platform
import time


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -((-x.numerator) // x.denominator)


def phi(x):
    integer = floor(x)
    fraction = x - integer
    return integer + fraction * fraction


def feasible_count(c, s, q, k):
    """Exact real-coordinate feasibility, including strict positivity."""
    if c < 1 or not 0 <= k <= c or q < 0 or q > c:
        return False
    if k == 0:
        return -c <= s <= 0 and s * s <= c * q and q <= phi(-s)
    m = c - k
    if not -m < s <= k:
        return False
    if s > 0:
        if k * q < s * s:
            return False
    elif m * q <= s * s:
        return False
    upper = min(2 * k + phi(-s), 2 * m + phi(s))
    if q > upper:
        return False
    if q == upper and s <= 2 * k - c - 1:
        return False
    return True


def feasible_interval(c, s, q):
    """Return all feasible counts as one integer interval, in O(1) operations."""
    if c < 1 or q < 0 or q > c or not -c <= s <= c:
        return None
    if q == 0:
        return (0, 0) if s == 0 else None
    zero_possible = s <= 0 and s * s <= c * q and q <= phi(-s)
    lower = max(1, ceil(s), ceil((q - phi(-s)) / 2))
    upper = min(c, ceil(c + s) - 1, floor(c + (phi(s) - q) / 2))
    if s > 0:
        lower = max(lower, ceil(s * s / q))
    else:
        upper = min(upper, ceil(c - s * s / q) - 1)
    if (lower <= upper and q == 2 * (c - upper) + phi(s)
            and s <= 2 * upper - c - 1):
        upper -= 1
    if zero_possible:
        assert lower > upper or lower == 1
        return (0, upper) if lower <= upper else (0, 0)
    return (lower, upper) if lower <= upper else None


def robust_interval(c, sl, su, ql, qu):
    """A sufficient enclosure for valid total-moment intervals, not box-optimal."""
    assert c >= 1 and sl <= su and ql <= qu
    sl, su = max(sl, F(-c)), min(su, F(c))
    ql, qu = max(ql, F(0)), min(qu, F(c))
    if sl > su or ql > qu:
        return None
    if qu == 0:
        return (0, 0) if sl <= 0 <= su else None
    lower = max(0, ceil(sl), ceil((ql - phi(-sl)) / 2))
    upper = min(c, floor(c + (phi(su) - ql) / 2),
                max(0, ceil(c + su) - 1))
    if sl > 0:
        lower = max(lower, ceil(sl * sl / qu))
    if su <= 0:
        upper = min(upper, max(0, ceil(c - su * su / qu) - 1))
    return (lower, upper) if lower <= upper else None


def moments(coords):
    return sum(coords, F(0)), sum((x * x for x in coords), F(0))


def expand(interval):
    return [] if interval is None else list(range(interval[0], interval[1] + 1))


def main():
    start = time.perf_counter()
    counts = dict(synthetic_supports=0, phase_inequalities=0,
                  arbitrary_moment_pairs=0, count_predicate_comparisons=0,
                  maximum_witnesses=0, minimum_witnesses=0,
                  robust_support_boxes=0, robust_example_corners=0,
                  cheaper_envelope_corners=0,
                  ambiguity_examples=0, endpoint_instability_examples=0,
                  algebraic_large_c_checks=0)

    # Every multiset on this bounded rational grid; permutations have the
    # same moments and count, so enumerating them would add no information.
    grid = [F(i, 4) for i in range(-4, 5)]
    for c in range(1, 7):
        for coords in combinations_with_replacement(grid, c):
            s, q = moments(coords)
            truth = sum(x > 0 for x in coords)
            interval = feasible_interval(c, s, q)
            assert interval is not None and interval[0] <= truth <= interval[1]
            assert feasible_count(c, s, q, truth)
            counts["synthetic_supports"] += 1
            a = (c + s) / 2
            theta = s - floor(s)
            eta = theta * (1 - theta)
            assert 2 * abs(truth - a) + eta <= c - q
            counts["phase_inequalities"] += 1
            delta = F(1, 100)
            enclosure = robust_interval(c, s - delta, s + delta, q - delta, q + delta)
            assert enclosure is not None and enclosure[0] <= truth <= enclosure[1]
            counts["robust_support_boxes"] += 1

    # Compare the closed constant-operation endpoint formula with the
    # independent per-K extremum conditions, including unrealizable pairs.
    for c in range(1, 9):
        for sn in range(-4 * c, 4 * c + 1):
            s = F(sn, 4)
            for qn in range(8 * c + 1):
                q = F(qn, 8)
                expected = [k for k in range(c + 1) if feasible_count(c, s, q, k)]
                actual = expand(feasible_interval(c, s, q))
                assert actual == expected, (c, s, q, actual, expected)
                counts["arbitrary_moment_pairs"] += 1
                counts["count_predicate_comparisons"] += c + 1

    # Attained maximum witnesses: all but at most one coordinate in each
    # sign class are endpoints. Construct only when strict positivity allows.
    for c in range(1, 9):
        for k in range(c + 1):
            m = c - k
            for sn in range(-4 * c, 4 * c + 1):
                s = F(sn, 4)
                if k == 0:
                    if not -c <= s <= 0:
                        continue
                    p, z = F(0), -s
                else:
                    if not -m < s <= k or s <= 2 * k - c - 1:
                        continue
                    p = min(F(k), s + m)
                    z = p - s
                positive = [F(1)] * floor(p)
                if p - floor(p):
                    positive.append(p - floor(p))
                positive += [F(0)] * (k - len(positive))
                negative = [-F(1)] * floor(z)
                if z - floor(z):
                    negative.append(-(z - floor(z)))
                negative += [F(0)] * (m - len(negative))
                coords = positive + negative
                ss, qq = moments(coords)
                assert len(coords) == c and ss == s
                assert sum(x > 0 for x in coords) == k
                assert qq == min(2 * k + phi(-s), 2 * m + phi(s))
                assert feasible_count(c, s, qq, k)
                counts["maximum_witnesses"] += 1

                # Attained lower endpoints for positive total sum, and K=0.
                if k == 0:
                    coords_min = [s / c] * c
                elif s > 0:
                    coords_min = [s / k] * k + [F(0)] * m
                else:
                    continue
                ss, qq = moments(coords_min)
                assert ss == s and sum(x > 0 for x in coords_min) == k
                assert feasible_count(c, s, qq, k)
                counts["minimum_witnesses"] += 1

    examples = []
    supplied = [
        ("energy_excludes_one_positive", [F(2, 5), F(3, 5)], F(1, 100)),
        ("mixed_sign_defect_above_one", [F(3, 5), F(9, 10), -F(1, 2)], F(1, 10)),
    ]
    for name, coords, delta in supplied:
        c = len(coords)
        s, q = moments(coords)
        truth = sum(x > 0 for x in coords)
        corners = []
        for es in (-delta, delta):
            for eq in (-delta, delta):
                shat, qhat = s + es, q + eq
                bounds = robust_interval(c, shat - delta, shat + delta,
                                         qhat - delta, qhat + delta)
                assert bounds == (truth, truth)
                corners.append(dict(s_hat=str(shat), q_hat=str(qhat), bounds=bounds))
                counts["robust_example_corners"] += 1
        examples.append(dict(name=name, coordinates=list(map(str, coords)),
                             c=c, s=str(s), q=str(q), defect=str(c - q),
                             exact_count=truth, total_moment_error=str(delta),
                             observed_error_corners=corners))

    # The existing degree-four majority envelope can certify even above 1.
    # Only a lower bound on Q_R is used; the degree-six exact Q_R is not read.
    coords = [F(3, 5), F(9, 10), -F(1, 2)]
    transformed = [(3 * z - z**3) / 2 for z in coords]
    sr = sum(transformed, F(0))
    envelope = sum(((1 - z * z)**2 for z in coords), F(0))
    assert sr == F(109, 100) and envelope == F(5041, 5000) > 1
    envelope_delta = F(1, 20)
    envelope_corners = []
    for es in (-envelope_delta, envelope_delta):
        for ee in (-envelope_delta, envelope_delta):
            shat, ehat = sr + es, envelope + ee
            bounds = robust_interval(3, shat - envelope_delta, shat + envelope_delta,
                                     3 - (ehat + envelope_delta), F(3))
            assert bounds == (2, 2)
            envelope_corners.append(dict(s_hat=str(shat), envelope_hat=str(ehat),
                                         bounds=bounds))
            counts["cheaper_envelope_corners"] += 1
    envelope_result = dict(coordinates=list(map(str, coords)),
                           transformed=list(map(str, transformed)), s_r=str(sr),
                           envelope=str(envelope), estimator_degree=3,
                           maximum_moment_degree=4, exact_count=2,
                           total_observation_error=str(envelope_delta),
                           exact_second_transformed_moment_used=False,
                           observed_error_corners=envelope_corners)

    # Equal first two moments with different exact counts; shared endpoint
    # padding gives a family without altering the moment defect.
    left, right = [F(1), -F(1, 2), -F(1, 2)], [F(1, 2), F(1, 2), -F(1)]
    for padding in range(12):
        l = left + [F(-1), F(1)] * padding
        r = right + [F(-1), F(1)] * padding
        assert moments(l) == moments(r)
        assert sum(x > 0 for x in l) + 1 == sum(x > 0 for x in r)
        s, q = moments(l)
        assert feasible_interval(len(l), s, q) == (padding + 1, padding + 2)
        counts["ambiguity_examples"] += 1

    endpoint = [F(-1), F(0), F(1)]
    assert feasible_interval(3, *moments(endpoint)) == (1, 1)
    for j in range(2, 17):
        eps = F(1, 2**j)
        nearby = [-F(1), eps, 1 - eps]
        s, q = moments(nearby)
        assert s == 0 and q == 2 - 2 * eps + 2 * eps * eps
        assert sum(x > 0 for x in nearby) == 2
        assert 0 < 2 - q < 2 * eps
        assert feasible_interval(3, s, q) == (1, 2)
        counts["endpoint_instability_examples"] += 1

    # These are algebraic moment fixtures; no exponentially long support is
    # allocated or purportedly read. They test integer-size dependence only.
    for c in (2**64, 2**128, 2**256):
        assert feasible_interval(c, F(c - 1), F(c - 1)) == (c - 1, c - 1)
        assert feasible_interval(c, F(c, 2), F(c, 4)) == (c, c)
        counts["algebraic_large_c_checks"] += 2

    report = {
        "status": "all exact assertions passed",
        "scope": "Real-coordinate feasibility; bounded supplied rational checks only.",
        "counts": counts,
        "examples": examples,
        "same_degree_envelope_above_one": envelope_result,
        "zero_endpoint_example": {"coordinates": ["-1", "0", "1"],
                                   "s": "0", "q": "2", "feasible_counts": [1, 1],
                                   "positive_noise_margin_claimed": False},
        "ambiguity_example": {"left": list(map(str, left)), "right": list(map(str, right)),
                              "s": "0", "q": "3/2", "feasible_counts": [1, 2]},
        "python": platform.python_version(),
        "elapsed_seconds": time.perf_counter() - start,
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    Path(__file__).with_name("two_moment_results.json").write_text(
        json.dumps(report, indent=2) + "\n"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
