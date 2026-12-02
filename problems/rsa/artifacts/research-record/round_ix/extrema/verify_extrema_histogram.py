#!/usr/bin/env python3
"""Bounded exact checks for supplied-component subset-product summaries.

Only explicitly supplied synthetic families below are used. There is no
unknown-factor input, recovery routine, network call, or target interface.
Python standard library only.
"""

from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
from math import comb, isqrt, prod
from pathlib import Path
import json
import platform
import time


@dataclass(frozen=True)
class Summary:
    count: int
    low: int
    high: int
    at_low: int
    at_high: int


def summarize(values):
    if not values:
        return None
    counts = Counter(values)
    low, high = min(counts), max(counts)
    return Summary(len(values), low, high, counts[low], counts[high])


def merge(left, right):
    if left is None:
        return right
    if right is None:
        return left
    low, high = min(left.low, right.low), max(left.high, right.high)
    return Summary(
        left.count + right.count, low, high,
        (left.at_low if left.low == low else 0)
        + (right.at_low if right.low == low else 0),
        (left.at_high if left.high == high else 0)
        + (right.at_high if right.high == high else 0),
    )


def multiply(left, right):
    if left is None or right is None:
        return None
    return Summary(
        left.count * right.count,
        left.low * right.low,
        left.high * right.high,
        left.at_low * right.at_low,
        left.at_high * right.at_high,
    )


def scale(summary, value):
    return Summary(summary.count, summary.low * value,
                   summary.high * value, summary.at_low, summary.at_high)


def state_bounds(summary, threshold):
    c, low, high, ml, mh = (summary.count, summary.low, summary.high,
                           summary.at_low, summary.at_high)
    if threshold < low:
        return 0, 0
    if threshold >= high:
        return c, c
    if threshold == low:
        return ml, ml
    if threshold == high - 1:
        return c - mh, c - mh
    return ml, c - mh


class Prefix:
    def __init__(self, events):
        self.positions = sorted(events)
        self.totals = [0]
        for position in self.positions:
            self.totals.append(self.totals[-1] + events[position])

    def at(self, threshold):
        return self.totals[bisect_right(self.positions, threshold)]


class ExtremaIndex:
    def __init__(self, components, resolution=1):
        assert components and all(isinstance(u, int) and u >= 2 for u in components)
        assert isinstance(resolution, int) and resolution >= 1
        self.components = tuple(components)
        self.q = resolution
        self.r = len(components)
        self.m = prod(components)
        self.total = 1 << self.r
        self.flags = [int(u & (u - 1) != 0) for u in components]
        self.e = sum(self.flags)
        self.weights = [(u ** resolution).bit_length() - 1 for u in components]
        self.j = sum(self.weights)
        self.d = (self.m ** resolution).bit_length() - 1 - self.j
        records = {(0, 0): Summary(1, 1, 1, 1, 1)}
        self.updates = 0
        self.staged_states = [1]
        for u, flag, weight in zip(components, self.flags, self.weights):
            following = dict(records)
            for (k, w), value in records.items():
                key = k + flag, w + weight
                following[key] = merge(following.get(key), scale(value, u))
                self.updates += 1
            records = following
            self.staged_states.append(len(records))
        self.records = records
        lower_events, upper_events = Counter(), Counter()
        for value in records.values():
            c, low, high, ml, mh = (value.count, value.low, value.high,
                                   value.at_low, value.at_high)
            if low == high:
                assert ml == mh == c
                lower_events[low] += c
                upper_events[low] += c
            else:
                interior = c - ml - mh
                assert interior >= 0
                if interior:
                    assert high - low >= 2
                lower_events[low] += ml
                lower_events[high] += mh
                upper_events[low] += ml
                upper_events[high] += mh
                if interior:
                    lower_events[high - 1] += interior
                    upper_events[low + 1] += interior
        self.lower = Prefix(lower_events)
        self.upper = Prefix(upper_events)
        assert self.lower.totals[-1] == self.upper.totals[-1] == self.total

    def bounds(self, threshold):
        return self.lower.at(threshold), self.upper.at(threshold)

    def scanned_bounds(self, threshold):
        rows = [state_bounds(value, threshold) for value in self.records.values()]
        return sum(x for x, _ in rows), sum(y for _, y in rows)

    def carry_bounds(self, threshold):
        t = ((2 * threshold + 1) ** self.q).bit_length() - 1 - self.q
        lower = upper = 0
        for (k, w), value in self.records.items():
            if k == 0:
                accepted = threshold > 0 and w <= self.q * (threshold.bit_length() - 1)
                lower += value.count * accepted
                upper += value.count * accepted
            else:
                ell, u = max(0, self.d - self.e + k), min(k, self.d + 1)
                lower += value.count * (w + u <= t)
                upper += value.count * (w + ell <= t)
        return lower, upper

    def plateau_bounds(self, threshold):
        if threshold < 1:
            return 0, 0
        if threshold >= self.m:
            return self.total, self.total
        dual = self.m // (threshold + 1)
        a = self.m // (dual + 1)
        b = self.m // dual - 1
        other_b = self.m // a - 1
        if a == dual:
            return self.total // 2, self.total // 2
        lb, _ = self.bounds(b)
        _, ua = self.bounds(a)
        _, ud = self.bounds(dual)
        le, _ = self.bounds(other_b)
        return max(lb, self.total - ud), min(ua, self.total - le)


def assignments(index):
    entries = [(1, 0, 0)]
    for u, flag, weight in zip(index.components, index.flags, index.weights):
        entries += [(a * u, k + flag, w + weight) for a, k, w in entries]
    return entries


def main():
    started = time.perf_counter()
    counts = Counter()
    # These are multiset algebra checks, separate from the DP recurrence.
    small_multisets = [[], [1], [2], [1, 1], [1, 2, 2], [2, 3, 5], [4, 4, 7, 9]]
    for left, right in product(small_multisets, repeat=2):
        assert merge(summarize(left), summarize(right)) == summarize(left + right)
        assert multiply(summarize(left), summarize(right)) == summarize(
            [x * y for x in left for y in right]
        )
        counts['multiset_homomorphism_checks'] += 2

    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
    families = [primes[:r] for r in range(1, 11)]
    families += [(5, 7, 11), (6, 6, 7, 5, 9), (3, 3, 5, 5),
                 (2, 4, 8, 16), (6, 10, 15), (4, 9, 25, 49),
                 (8, 27, 125), (17, 18, 19, 20, 21, 22)]
    improvements = []
    for components in families:
        for q in (1, 2, 4, 8):
            index = ExtremaIndex(components, q)
            groups = {}
            entries = assignments(index)
            values = sorted(a for a, _, _ in entries)
            for a, k, w in entries:
                groups.setdefault((k, w), []).append(a)
            reference = {key: summarize(group) for key, group in groups.items()}
            assert index.records == reference
            counts['histogram_record_equalities'] += 1
            for (k, w), record in index.records.items():
                other = index.records[index.e - k, index.j - w]
                assert record.count == other.count
                assert record.low * other.high == index.m
                assert record.high * other.low == index.m
                assert record.at_low == other.at_high
                assert record.at_high == other.at_low
                counts['complement_record_checks'] += 1
            thresholds = {0, 1, 2, 3, 5, 10, 31, 99, isqrt(index.m),
                          index.m // 2, index.m, index.m + 5}
            for endpoint in index.lower.positions + index.upper.positions:
                thresholds.update((max(0, endpoint - 1), endpoint))
            if len(components) <= 8:
                for value in values:
                    thresholds.update((value - 1, value))
            for threshold in sorted(thresholds):
                truth = bisect_right(values, threshold)
                bounds = index.bounds(threshold)
                assert bounds == index.scanned_bounds(threshold)
                counts['prefix_event_equalities'] += 1
                assert bounds[0] <= truth <= bounds[1]
                counts['direct_count_bracket_checks'] += 1
                carry = index.carry_bounds(threshold)
                assert carry[0] <= bounds[0] <= bounds[1] <= carry[1]
                counts['carry_domination_checks'] += 1
                refined = index.plateau_bounds(threshold)
                assert bounds[0] <= refined[0] <= truth <= refined[1] <= bounds[1]
                counts['plateau_count_bracket_checks'] += 1
                counts['carry_exact_queries'] += carry[0] == carry[1]
                counts['extrema_exact_queries'] += bounds[0] == bounds[1]
                counts['extrema_plateau_exact_queries'] += refined[0] == refined[1]
                if len(improvements) < 6 and bounds[0] == bounds[1] and carry[0] != carry[1]:
                    improvements.append(dict(components=components, q=q, threshold=threshold,
                                             true_count=truth, carry=carry, extrema=bounds))

    # The previous exponential-resolution family is completely separated at Q=1.
    for b in range(3, 129):
        x = 1 << b
        index = ExtremaIndex((x - 1, x + 1), 1)
        assert len(index.records) == 4
        assert all(record.count == 1 for record in index.records.values())
        values = sorted((1, x - 1, x + 1, x * x - 1))
        for threshold in (0, 1, x - 2, x - 1, x, x + 1, index.m - 1, index.m):
            truth = bisect_right(values, threshold)
            assert index.bounds(threshold) == (truth, truth)
            assert index.plateau_bounds(threshold) == (truth, truth)
            counts['former_obstruction_fixed_q_checks'] += 1

    # Resolution alone is not a refinement of the exact-extrema partition.
    components, threshold = (6, 6, 7, 5, 9), 41
    low_q, high_q = ExtremaIndex(components, 1), ExtremaIndex(components, 2)
    actual = sum(a <= threshold for a, _, _ in assignments(low_q))
    assert actual == 10
    assert low_q.bounds(threshold) == low_q.plateau_bounds(threshold) == (10, 10)
    assert high_q.bounds(threshold) == high_q.plateau_bounds(threshold) == (10, 12)
    counts['doubling_nonmonotonicity_witnesses'] += 1
    nonmonotonicity = dict(components=components, threshold=threshold, true_count=actual,
                          q1=low_q.plateau_bounds(threshold), q2=high_q.plateau_bounds(threshold))

    ambiguity = []
    for r in (4, 6, 8, 10, 12, 32):
        s = r // 2
        b = (8 * r * r - 1).bit_length()
        x = 1 << b
        components = tuple(x + i for i in range(1, r + 1))
        index = ExtremaIndex(components, 1)
        assert len(index.records) == r + 1
        low = prod(components[:s])
        high = prod(components[s:])
        middle_count = comb(r, s)
        middle = index.records[s, b * s]
        assert middle == Summary(middle_count, low, high, 1, 1)
        assert 7 * high <= 8 * low
        assert high - low > 4
        threshold = low + 1
        dual = index.m // (threshold + 1)
        a = index.m // (dual + 1)
        bound_b = index.m // dual - 1
        other_b = index.m // a - 1
        assert (dual, a, bound_b, other_b) == (high - 3, threshold, threshold, high - 3)
        base = sum(comb(r, k) for k in range(s))
        predicted = (base + 1, base + middle_count - 1)
        assert index.bounds(threshold) == index.plateau_bounds(threshold) == predicted
        # The strict second-smallest-product gap has its own exact witness.
        second = low // (x + s) * (x + s + 1)
        assert second - low == prod(components[:s - 1]) > 1
        expected_true_count = base + 1
        literal = r <= 12
        if literal:
            actual = sum(value <= threshold for value, _, _ in assignments(index))
            assert actual == expected_true_count
            counts['large_ambiguity_literal_checks'] += 1
        counts['large_ambiguity_structural_checks'] += 1
        ambiguity.append(dict(components=r, resolution=1, occupied_states=len(index.records),
                              recurrence_updates=index.updates, total_product_bits=index.m.bit_length(),
                              middle_state_count=middle_count, final_bracket=predicted,
                              bracket_width=middle_count - 2,
                              true_count_by_proved_formula=expected_true_count,
                              literal_enumeration_checked=literal))

    # Sharpness of the record-only bracket by attainable integer multisets.
    for low in range(1, 5):
        for high in range(low + 3, low + 8):
            for ml, mh, interior in product((1, 2), (1, 2), (0, 1, 3)):
                record = Summary(ml + mh + interior, low, high, ml, mh)
                for threshold in range(low + 1, high - 1):
                    left = [low] * ml + [high] * mh + [threshold + 1] * interior
                    right = [low] * ml + [high] * mh + [threshold] * interior
                    assert summarize(left) == summarize(right) == record
                    bounds = state_bounds(record, threshold)
                    assert sum(v <= threshold for v in left) == bounds[0]
                    assert sum(v <= threshold for v in right) == bounds[1]
                    counts['record_bound_sharpness_checks'] += 1

    report = dict(
        status='all exact assertions passed',
        scope='Supplied-component finite families; no unknown-factor evaluator or recovery routine.',
        python=platform.python_version(),
        source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        elapsed_seconds=time.perf_counter() - started,
        counts=dict(counts),
        improvements=improvements,
        doubling_nonmonotonicity=nonmonotonicity,
        large_ambiguity_family=ambiguity,
    )
    Path(__file__).with_name('extrema_histogram_results.json').write_text(
        json.dumps(report, indent=2) + '\n'
    )
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
