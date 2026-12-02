#!/usr/bin/env python3
"""Exact bounded checks for supplied-component subset-product count certificates.

Only the fixed synthetic families below are used. This file accepts no target
integer, does not find unknown factors, and makes no network requests.
"""
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import json
import platform
import time


def is_power_of_two(u):
    return u > 0 and (u & (u - 1)) == 0


class Index:
    """Sparse (non-power-of-two cardinality, rounded log sum) histogram."""
    def __init__(self, components, resolution):
        assert components and all(isinstance(u, int) and u >= 2 for u in components)
        assert isinstance(resolution, int) and resolution >= 1
        self.components = tuple(components)
        self.q = resolution
        self.r = len(components)
        self.total = 1 << self.r
        self.m = prod(components)
        self.flags = [int(not is_power_of_two(u)) for u in components]
        self.e = sum(self.flags)
        self.weights = [(u ** resolution).bit_length() - 1 for u in components]
        self.j = sum(self.weights)
        self.d = (self.m ** resolution).bit_length() - 1 - self.j
        if self.e:
            assert 0 <= self.d < self.e
        else:
            assert self.d == 0
        histogram = {(0, 0): 1}
        additions = 0
        staged_states = [1]
        for flag, weight in zip(self.flags, self.weights):
            following = dict(histogram)
            for (k, w), amount in histogram.items():
                key = (k + flag, w + weight)
                following[key] = following.get(key, 0) + amount
                additions += 1
            histogram = following
            staged_states.append(len(histogram))
        self.histogram = histogram
        self.additions = additions
        self.staged_states = staged_states
        self.rows = []
        self.prefixes = []
        for k in range(self.e + 1):
            row = sorted((w, amount) for (kk, w), amount in histogram.items() if kk == k)
            xs = []
            prefix = [0]
            for w, amount in row:
                xs.append(w)
                prefix.append(prefix[-1] + amount)
            self.rows.append(xs)
            self.prefixes.append(prefix)
        assert sum(p[-1] for p in self.prefixes) == self.total

    def prefix(self, k, bound):
        return self.prefixes[k][bisect_right(self.rows[k], bound)]

    def threshold_bin(self, threshold):
        assert isinstance(threshold, int) and threshold >= 0
        return ((2 * threshold + 1) ** self.q).bit_length() - 1 - self.q

    def old_bounds(self, threshold):
        t = self.threshold_bin(threshold)
        return (sum(self.prefix(k, t - self.r) for k in range(self.e + 1)),
                sum(self.prefix(k, t) for k in range(self.e + 1)))

    def error_interval(self, k):
        assert 1 <= k <= self.e
        return max(0, self.d - self.e + k), min(k, self.d + 1)

    def row_bounds(self, threshold, use_carry=True):
        # k=0 products are powers of two, so this row is handled exactly.
        power_count = (self.prefix(0, self.q * (threshold.bit_length() - 1))
                       if threshold >= 1 else 0)
        t = self.threshold_bin(threshold)
        bounds = [(power_count, power_count)]
        for k in range(1, self.e + 1):
            ell, u = self.error_interval(k) if use_carry else (0, k)
            bounds.append((self.prefix(k, t - u), self.prefix(k, t - ell)))
        return bounds

    def bounds(self, threshold, use_carry=True):
        rows = self.row_bounds(threshold, use_carry)
        return sum(lower for lower, _ in rows), sum(upper for _, upper in rows)

    def reflected_bounds(self, threshold):
        lower, upper = self.bounds(threshold)
        dual = self.m // (threshold + 1)
        other_lower, other_upper = self.bounds(dual)
        if dual == threshold:
            return self.total // 2, self.total // 2
        return max(lower, self.total - other_upper), min(upper, self.total - other_lower)

    def plateau_bounds(self, threshold):
        if threshold < 1:
            return 0, 0
        if threshold >= self.m:
            return self.total, self.total
        dual = self.m // (threshold + 1)
        a = self.m // (dual + 1)
        b = self.m // dual - 1
        other_b = self.m // a - 1
        assert a <= threshold <= b
        assert self.m // (a + 1) == dual
        if a == dual:
            return self.total // 2, self.total // 2
        lower_b, _ = self.bounds(b)
        _, upper_a = self.bounds(a)
        _, upper_dual = self.bounds(dual)
        lower_other_b, _ = self.bounds(other_b)
        return (max(lower_b, self.total - upper_dual),
                min(upper_a, self.total - lower_other_b))

    def category_plateau_bounds(self, threshold):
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
        at_a, at_b = self.row_bounds(a), self.row_bounds(b)
        at_dual, at_other_b = self.row_bounds(dual), self.row_bounds(other_b)
        lower = upper = 0
        for k in range(self.e + 1):
            mass = self.prefixes[k][-1]
            other_k = self.e - k
            assert self.prefixes[other_k][-1] == mass
            lower += max(at_b[k][0], mass - at_dual[other_k][1])
            upper += min(at_a[k][1], mass - at_other_b[other_k][0])
        return lower, upper


def assignments(index):
    """Independent bounded enumeration, exclusively for verification."""
    rows = [(1, 0, 0)]
    for component, flag, weight in zip(index.components, index.flags, index.weights):
        rows += [(a * component, k + flag, w + weight) for a, k, w in rows]
    return rows


def bracket_width(bounds):
    return bounds[1] - bounds[0]


def main():
    started = time.perf_counter()
    prime_list = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
                  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131)
    families = [prime_list[:r] for r in range(1, 13)]
    families += [(4, 9, 25, 49), (8, 27, 125, 343), (2, 5, 11, 113),
                 (2, 4, 8, 16), (3, 3, 5, 5), (5, 7, 11), (6, 10, 15)]
    resolutions = (1, 2, 4, 8, 16, 32, 64, 128)
    counts = Counter()
    examples = []
    max_sparse_states = 0
    for components in families:
        m = prod(components)
        initial = Index(components, 1)
        values = sorted(a for a, _, _ in assignments(initial))
        thresholds = sorted(set((0, 1, 2, 3, 5, 10, 31, 99, isqrt(m), m // 2, m, m + 5)))
        if len(components) <= 4:
            thresholds = sorted(set(thresholds + values + [a - 1 for a in values]))
        previous_intervals = None
        previous = {}
        for q in resolutions:
            index = Index(components, q)
            max_sparse_states = max(max_sparse_states, len(index.histogram))
            rows = assignments(index)
            reference = Counter((k, w) for _, k, w in rows)
            assert index.histogram == reference
            counts['histogram_equalities'] += 1
            for (k, w), amount in index.histogram.items():
                assert index.histogram.get((index.e - k, index.j - w), 0) == amount
                counts['histogram_complement_identities'] += 1
            current_intervals = []
            for a, k, w in rows:
                if k:
                    ell, u = index.error_interval(k)
                    assert u - ell == min(k, index.e - k + 1, index.d + 1, index.e - index.d)
                    assert u - ell <= (index.e + 1) // 2
                    assert (1 << (w + ell)) < a ** q < (1 << (w + u))
                    current_intervals.append((w + ell, w + u))
                else:
                    assert a ** q == 1 << w
                    current_intervals.append((w, w))
                counts['exact_assignment_interval_checks'] += 1
            if previous_intervals is not None:
                for (old_l, old_u), (new_l, new_u) in zip(previous_intervals, current_intervals):
                    assert 2 * old_l <= new_l <= new_u <= 2 * old_u
                    counts['interval_doubling_checks'] += 1
            previous_intervals = current_intervals
            for threshold in thresholds:
                actual = bisect_right(values, threshold)
                dual = m // (threshold + 1)
                assert actual + bisect_right(values, dual) == index.total
                counts['exact_complement_cdf_checks'] += 1
                actual_rows = Counter(k for a, k, _ in rows if a <= threshold)
                dual_rows = Counter(k for a, k, _ in rows if a <= dual)
                for k in range(index.e + 1):
                    assert actual_rows[k] + dual_rows[index.e - k] == index.prefixes[k][-1]
                    counts['row_complement_cdf_checks'] += 1
                old = index.old_bounds(threshold)
                cardinality = index.bounds(threshold, use_carry=False)
                carry = index.bounds(threshold)
                reflected = index.reflected_bounds(threshold)
                plateau = index.plateau_bounds(threshold)
                category_plateau = index.category_plateau_bounds(threshold)
                assert category_plateau == plateau
                counts['category_plateau_no_gain_checks'] += 1
                chain = (old, cardinality, carry, reflected, plateau, category_plateau)
                for lower, upper in chain:
                    assert lower <= actual <= upper
                    counts['count_bracket_checks'] += 1
                for wider, narrower in zip(chain, chain[1:]):
                    assert wider[0] <= narrower[0] <= narrower[1] <= wider[1]
                    counts['within_resolution_refinement_checks'] += 1
                if threshold in previous:
                    for wider, narrower in zip(previous[threshold], chain):
                        assert wider[0] <= narrower[0] <= narrower[1] <= wider[1]
                        counts['bracket_doubling_checks'] += 1
                previous[threshold] = chain
                for label, bounds in zip(('old', 'cardinality', 'carry', 'reflection', 'plateau', 'category_plateau'), chain):
                    counts[label + '_exact_queries'] += int(bounds[0] == bounds[1])
                counts['cardinality_strictly_tighter_than_old'] += int(bracket_width(cardinality) < bracket_width(old))
                counts['carry_strictly_tighter_than_cardinality'] += int(bracket_width(carry) < bracket_width(cardinality))
                counts['reflection_strictly_tighter_than_carry'] += int(bracket_width(reflected) < bracket_width(carry))
                counts['plateau_strictly_tighter_than_reflection'] += int(bracket_width(plateau) < bracket_width(reflected))
                counts['category_plateau_strictly_tighter_than_global'] += int(bracket_width(category_plateau) < bracket_width(plateau))
                if (bracket_width(carry) < bracket_width(cardinality)
                        or bracket_width(plateau) < bracket_width(reflected)
                        or bracket_width(category_plateau) < bracket_width(plateau)):
                    examples.append(dict(components=list(components), q=q, threshold=threshold,
                                         actual=actual, old=old, cardinality=cardinality,
                                         carry=carry, reflection=reflected, plateau=plateau,
                                         category_plateau=category_plateau,
                                         global_carry=index.d, nonpower_components=index.e))
                if 1 <= threshold < m:
                    a = m // (dual + 1)
                    b = m // dual - 1
                    other_b = m // a - 1
                    assert bisect_right(values, a) == actual == bisect_right(values, b)
                    assert bisect_right(values, dual) == bisect_right(values, other_b)
                    counts['exact_plateau_checks'] += 1
        # The midpoint identity must count multiplicities when products collide.
        root = isqrt(m)
        middle_mass = values.count(root) if root * root == m else 0
        assert 2 * bisect_right(values, root) == (1 << len(components)) + middle_mass
        coprime = all(gcd(components[i], components[j]) == 1
                      for i in range(len(components)) for j in range(i))
        if coprime:
            assert middle_mass == 0
            assert bisect_right(values, root) == 1 << (len(components) - 1)
        counts['midpoint_identity_checks'] += 1

    # A bounded counterexample: two assignments in the SAME retained state
    # lie on opposite sides of T; even the plateau bound remains non-exact.
    collision_index = Index((5, 7, 11), 1)
    collision_threshold = 5
    collision_rows = [(a, k, w) for a, k, w in assignments(collision_index)
                      if (k, w) == (1, 2)]
    assert collision_rows == [(5, 1, 2), (7, 1, 2)]
    assert 5 <= collision_threshold < 7
    collision_actual = sum(a <= collision_threshold for a, _, _ in assignments(collision_index))
    collision_bracket = collision_index.category_plateau_bounds(collision_threshold)
    assert collision_bracket[0] < collision_bracket[1]
    collision = dict(components=[5, 7, 11], q=1, threshold=collision_threshold,
                     same_state_products=[5, 7], state=[1, 2],
                     actual_count=collision_actual, final_bracket=collision_bracket)

    # An explicit resolution obstruction for THESE certificate formulas.
    # Direct comparison of the supplied components solves these examples.
    # No computational lower bound for other representations is claimed.
    resolution_obstruction = []
    for b in range(3, 13):
        x = 1 << b
        threshold = x - 2
        for q in range(1, x // 8 + 1):
            index = Index((x - 1, x + 1), q)
            assert index.weights == [b * q - 1, b * q]
            assert index.d == 0
            assert index.threshold_bin(threshold) == b * q - 1
            assert index.threshold_bin(x + 1) == b * q
            assert index.bounds(threshold) == (1, 2)
            assert index.bounds(x + 1) == (2, 3)
            assert index.reflected_bounds(threshold) == (1, 2)
            assert index.plateau_bounds(threshold) == (1, 2)
            assert index.category_plateau_bounds(threshold) == (1, 2)
            assert sum(a <= threshold for a, _, _ in assignments(index)) == 1
            counts['resolution_obstruction_checks'] += 1
        resolution_obstruction.append(dict(b=b, components=[x - 1, x + 1],
                                           threshold=threshold, all_q_from=1,
                                           all_q_through=x // 8, final_bracket=[1, 2],
                                           actual=1, occupied_states=4))

    # The same large fixed family as Round VII. Only four small thresholds
    # are independently checked; these are also easy by ordinary enumeration.
    large_examples = []
    large_components = prime_list
    large_m = prod(large_components)
    for q in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512):
        index = Index(large_components, q)
        max_sparse_states = max(max_sparse_states, len(index.histogram))
        queries = []
        for threshold in (3, 10, 100, 1000):
            actual = sum(large_m % a == 0 for a in range(1, threshold + 1))
            old = index.old_bounds(threshold)
            cardinality = index.bounds(threshold, use_carry=False)
            carry = index.bounds(threshold)
            plateau = index.plateau_bounds(threshold)
            category_plateau = index.category_plateau_bounds(threshold)
            for lower, upper in (old, cardinality, carry, plateau, category_plateau):
                assert lower <= actual <= upper
                counts['large_family_count_bracket_checks'] += 1
            queries.append(dict(threshold=threshold, exact_reference=actual, old=old,
                                cardinality=cardinality, carry=carry, plateau=plateau,
                                category_plateau=category_plateau))
        large_examples.append(dict(q=q, occupied_states=len(index.histogram),
                                   rectangular_state_bound=(index.e + 1) * (index.j + 1),
                                   count_additions=index.additions, global_carry=index.d,
                                   weight_sum=index.j, queries=queries))

    # Choose concise witnesses emphasizing the global-carry and plateau steps.
    selected = []
    for predicate in (
            lambda row: bracket_width(row['carry']) < bracket_width(row['cardinality']),
            lambda row: bracket_width(row['plateau']) < bracket_width(row['reflection']),
            lambda row: (1 < row['threshold'] < prod(row['components'])
                         and row['carry'][0] == row['carry'][1]
                         and row['cardinality'][0] != row['cardinality'][1]),
            lambda row: row['plateau'][0] == row['plateau'][1] and row['reflection'][0] != row['reflection'][1],
            lambda row: bracket_width(row['category_plateau']) < bracket_width(row['plateau'])):
        witness = next((row for row in examples if predicate(row)), None)
        if witness is not None and witness not in selected:
            selected.append(witness)
    result = dict(
        status='all exact assertions passed',
        scope='Fixed supplied-component finite families; no unknown-factor recovery or external targets.',
        family_count=len(families), resolutions=list(resolutions), counts=dict(counts),
        improvement_examples=selected, residual_ambiguity_counterexample=collision,
        exponential_resolution_obstruction=resolution_obstruction,
        large_family=dict(components=32, assignments=1 << 32,
                          product_bits=large_m.bit_length(), examples=large_examples),
        largest_occupied_state_space=max_sparse_states,
        limitations=[
            'The input includes every component. This does not construct an evaluator from an unfactored product.',
            'The two-dimensional histogram can use an extra factor e in state space.',
            'Worst-case exactness still permits resolution exponential in input bit length.',
            'The large-family small thresholds are easy by ordinary pruning and are not a speed record.',
            'A state may contain products on both sides of a threshold; the final certificate may remain uncertain.',
            'Row-wise reflection is redundant for these specific total-carry intervals; it is retained as a checked negative result.'
        ],
        python=platform.python_version(),
        source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        elapsed_seconds=time.perf_counter() - started)
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
