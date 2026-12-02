"""Reproducible bounded audit of coverage_windows; no factor-search benchmark."""
import hashlib
import json
import random
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

from coverage_windows import (Endpoint, Window, window_intervals,
                              merge_intervals, prune_windows, direct_contains)

ROOT = Path(__file__).resolve().parent
COUNTS = {"surd_comparisons": 0, "rational_memberships": 0,
          "union_preservation": 0, "integer_factor_memberships": 0,
          "special_cases": 0, "shared_multiplicity_bound": 0}
RNG = random.Random(20261202)


def canonical_small(endpoint):
    """Independent tiny-radicand equality oracle, by extracting square factors."""
    d = endpoint.d
    if not endpoint.s or not d:
        return Fraction(endpoint.a, endpoint.c), Fraction(0), 0
    root = max(k for k in range(1, isqrt(d) + 1) if d % (k * k) == 0)
    base = d // (root * root)
    coefficient = Fraction(endpoint.s * root, endpoint.c)
    constant = Fraction(endpoint.a, endpoint.c)
    if base == 1:
        return constant + coefficient, Fraction(0), 0
    return constant, coefficient, base


def enclosure(endpoint, precision):
    scale = 1 << precision
    lower = isqrt(endpoint.d * scale * scale)
    upper = lower if lower * lower == endpoint.d * scale * scale else lower + 1
    lo, hi = Fraction(lower, scale), Fraction(upper, scale)
    if endpoint.s < 0:
        lo, hi = -hi, -lo
    elif not endpoint.s:
        lo = hi = Fraction(0)
    return ((endpoint.a + lo) / endpoint.c, (endpoint.a + hi) / endpoint.c)


def compare_oracle(left, right):
    if canonical_small(left) == canonical_small(right):
        return 0
    for precision in (16, 32, 64, 128, 256, 512):
        a, b = enclosure(left, precision)
        c, d = enclosure(right, precision)
        if b < c:
            return -1
        if d < a:
            return 1
    raise AssertionError("independent rational enclosures failed to separate")


def record(category, condition):
    assert condition, category
    COUNTS[category] += 1


def audit_comparisons():
    exact_cases = [
        (Endpoint(0, 1, 2), Endpoint(0, 1, 8, 2)),
        (Endpoint(3, -1, 4), Endpoint.rational(1)),
        (Endpoint(0, -1, 12, 2), Endpoint(0, -1, 3))
    ]
    for left, right in exact_cases:
        record("surd_comparisons", left.compare(right) == 0)
    for _ in range(6000):
        left = Endpoint(RNG.randint(-30, 30), RNG.choice((-1, 0, 1)),
                        RNG.randrange(201), RNG.randint(1, 12))
        right = Endpoint(RNG.randint(-30, 30), RNG.choice((-1, 0, 1)),
                         RNG.randrange(201), RNG.randint(1, 12))
        record("surd_comparisons", left.compare(right) == compare_oracle(left, right))


def audit_membership():
    for label in range(500):
        n = RNG.randint(2, 10000)
        a, b = RNG.randint(1, 12), RNG.randint(1, 12)
        lower = RNG.randint(-20, 700)
        upper = lower + RNG.randint(0, 200)
        window = Window(a, b, lower, upper, label)
        domain = (Fraction(1, 3), Fraction(500))
        intervals = window_intervals(n, window, domain)
        for _ in range(45):
            p = Fraction(RNG.randint(1, 3000), RNG.randint(1, 15))
            expected = domain[0] <= p <= domain[1] and direct_contains(n, window, p)
            record("rational_memberships", any(i.contains(p) for i in intervals) == expected)


def audit_pruning():
    examples = []
    for family in range(120):
        n = RNG.randint(2, 2000)
        domain = (Fraction(1), Fraction(n))
        windows = []
        for label in range(RNG.randint(1, 45)):
            a, b = RNG.randint(1, 9), RNG.randint(1, 9)
            baseline = isqrt(4 * a * b * n)
            lower = baseline + RNG.randint(-10, 50)
            upper = lower + RNG.randint(0, 80)
            windows.append(Window(a, b, lower, upper, label))
        labels, union, selected = prune_windows(n, windows, domain)
        retained = [w for w in windows if w.label in labels]
        kept_union = merge_intervals([i for w in retained for i in window_intervals(n, w, domain)])
        record("union_preservation", len(union) == len(kept_union))
        for old, new in zip(union, kept_union):
            record("union_preservation", old.left == new.left and old.right == new.right)
        for p in range(1, n + 1):
            if n % p == 0:
                record("integer_factor_memberships",
                       any(direct_contains(n, w, p) for w in windows) ==
                       any(direct_contains(n, w, p) for w in retained))
        if family < 5:
            examples.append({"N": n, "supplied_windows": len(windows),
                             "retained_parent_windows": len(labels),
                             "selected_branches": len(selected), "union_components": len(union)})
    # Duplicate+nested dense windows: a public reduction from 100 windows to 1.
    n = 101 * 103
    windows = [Window(1, 1, 0, 204 + i, i) for i in range(100)]
    labels, union, selected = prune_windows(n, windows, (1, n))
    record("special_cases", labels == [99] and len(union) == 1)
    examples.append({"name": "nested", "N": n, "supplied_windows": 100,
                     "retained_parent_windows": len(labels), "selected_branches": len(selected)})
    # Tangency and two isolated solutions are retained exactly.
    for n, w, points in [(36, Window(1, 1, 12, 12, 0), [6]),
                         (35, Window(1, 1, 12, 12, 0), [5, 7])]:
        intervals = window_intervals(n, w, (1, n))
        record("special_cases", len(intervals) == len(points))
        for interval, point in zip(intervals, points):
            record("special_cases", interval.left == point and interval.right == point)
    # With N=10403, only x near 0 is covered by S <= 205; p=202 lies outside.
    n = 10403
    window = Window(1, 1, 0, 205, 0)
    intervals = window_intervals(n, window, (Fraction(1), Fraction(n)))
    record("special_cases", not any(i.contains(Fraction(202)) for i in intervals))
    examples.append({"name": "rational_gap_witness", "N": n,
                     "a": 1, "b": 1, "lower": 0, "upper": 205,
                     "p_witness": 202,
                     "exact_sum_at_witness": str(Fraction(n, 202) + 202)})
    return examples


def audit_shared_multiplicity():
    # Count ordered coprime coefficient pairs directly for tiny multipliers.
    # The proved maximum is attained at 30030; inequality uses integers only.
    for multiplier in list(range(1, 2049)) + [30030]:
        count = 0
        for a in range(1, isqrt(multiplier) + 1):
            if multiplier % a == 0:
                b = multiplier // a
                if gcd(a, b) == 1:
                    count += 1 if a == b else 2
        record("shared_multiplicity_bound", count**4 * 30030 <= 64**4 * multiplier)
        if multiplier == 30030:
            record("shared_multiplicity_bound", count == 64 and count**4 * 30030 == 64**4 * multiplier)


def main():
    audit_comparisons()
    audit_membership()
    examples = audit_pruning()
    audit_shared_multiplicity()
    result = {"status": "PASS", "seed": 20261202,
              "scope": "bounded exact interval geometry; no RSA factor attempts or timing claims",
              "checks": COUNTS, "total_checks": sum(COUNTS.values()),
              "examples": examples,
              "source_sha256": hashlib.sha256((ROOT / "coverage_windows.py").read_bytes()).hexdigest()}
    (ROOT / "coverage_audit_results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
