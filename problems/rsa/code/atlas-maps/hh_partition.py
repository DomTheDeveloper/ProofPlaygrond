"""Certified union-mask hierarchy for a common raw HH index interval.

The planner never enumerates the interval or a CRT residue table.  Its chosen
candidate bound plus residue-preparation bound is at most J+1; its candidate
bound alone is at most the unfiltered interval length J.  Planning
is additional charged work: O(R*P*log(2R)) small-symbol operations with direct
byte masks, P=sum(fresh primes), plus integer normalization/count arithmetic.
This is not a wall-time guarantee and does not improve a factoring exponent.
"""
from dataclasses import dataclass
from itertools import groupby
from math import prod, isqrt


@dataclass
class _Node:
    first: int
    last: int
    masks: tuple
    intervals: tuple
    width: int
    survivors: int
    upper: int
    preparation: int
    score: int
    selected_upper: int
    selected_preparation: int
    group_count: int
    choice: str
    left: object = None
    right: object = None


def _raw_masks(row):
    """Compile weighted-sum masks into the ORIGINAL common i coordinate."""
    result = []
    for ell, mask in row.masks:
        offset, step = row.tau % ell, row.step % ell
        result.append((ell, bytes(mask[(offset + step * i) % ell]
                                  for i in range(ell))))
    return tuple(result)


def _union(left, right):
    if tuple(p for p, _ in left) != tuple(p for p, _ in right):
        raise ValueError('union masks require the same fresh primes')
    return tuple((ell, bytes(a | b for a, b in zip(lm, rm)))
                 for (ell, lm), (_, rm) in zip(left, right))


def period_bound(length, period, survivors):
    """Upper bound in ANY length-J interval; exact when period divides J."""
    if length < 0 or period < 1 or not 0 <= survivors <= period:
        raise ValueError('invalid periodic count parameters')
    q, remainder = divmod(length, period)
    return q * survivors + min(remainder, survivors)


def _merge_intervals(left, right=()):
    """Linear merge of two sorted disjoint interval lists, dropping empties."""
    result = []
    a = b = 0
    while a < len(left) or b < len(right):
        if b == len(right) or (a < len(left) and left[a] <= right[b]):
            lo, hi = left[a]
            a += 1
        else:
            lo, hi = right[b]
            b += 1
        if lo == hi:
            continue
        if result and lo <= result[-1][1]:
            result[-1] = (result[-1][0], max(hi, result[-1][1]))
        else:
            result.append((lo, hi))
    return tuple(result)


def partition_plan(rows, i_start, i_stop, *, mode='hierarchy', windows=None):
    """Return (collision plans, H, proxy, certificate metadata).

    Modes: hierarchy optimizes a fixed balanced hierarchy of lexicographically
    sorted raw signatures; unfiltered selects the one-list baseline.  Each
    selected group uses a product of local union masks, which may admit more
    indices than the exact union of its row predicates but never loses a row
    witness. Optional per-row windows must lie inside the common interval.
    Optimize candidate upper bound plus min(period survivors, union width).
    In a tie, retain one group; prefer unfiltered when its bound ties.
    """
    rows = tuple(rows)
    if not rows:
        raise ValueError('at least one row is required')
    if not all(isinstance(x, int) for x in (i_start, i_stop)):
        raise TypeError('interval endpoints must be integers')
    if i_stop < i_start:
        raise ValueError('invalid half-open interval')
    if mode not in ('hierarchy', 'unfiltered'):
        raise ValueError('partition mode must be hierarchy or unfiltered')
    N, step, primes = rows[0].N, rows[0].step, tuple(rows[0].index.flags)
    if any((r.N, r.step, tuple(r.index.flags)) != (N, step, primes) for r in rows):
        raise ValueError('rows require common N, step and prime index')
    J = i_stop - i_start
    H = max(0, J - 1)
    if windows is None:
        windows = ((i_start, i_stop),) * len(rows)
    else:
        windows = tuple(tuple(w) for w in windows)
        if len(windows) != len(rows) or any(len(w) != 2 for w in windows):
            raise ValueError('one pair of endpoints is required per row')
        if any(not all(isinstance(x, int) for x in w) or
               not i_start <= w[0] <= w[1] <= i_stop for w in windows):
            raise ValueError('row windows must lie inside the common interval')
    if mode == 'unfiltered':
        members = [(i, row, 0) for i, row in enumerate(rows)]
        intervals = _merge_intervals(sorted(windows))
        W = sum(hi - lo for lo, hi in intervals)
        H = max(0, intervals[-1][1] - intervals[0][0] - 1) if intervals else 0
        plans = [((), members, intervals, 1, 1, W)]
        stats = {'mode': mode, 'baseline_babies': J, 'candidate_upper_bound': W,
                 'enumeration_preparation_bound': min(1, W),
                 'declared_list_work_bound': W + min(1, W), 'groups': 1,
                 'distinct_raw_signatures': None, 'hierarchy_nodes': 0,
                 'local_mask_cells_compiled': 0, 'union_mask_cells': 0,
                 'period': 1, 'selection': [{'rows': len(rows), 'kind': 'unfiltered',
                                           'candidate_upper_bound': W,
                                           'union_positions': W,
                                           'intervals': len(intervals)}]}
        return plans, H, W + min(1, W) + isqrt(H) + 1, stats

    records = sorted((_raw_masks(row), idx, row, windows[idx])
                     for idx, row in enumerate(rows))
    period = prod(ell for ell, _ in records[0][0])
    leaves = []
    position = 0
    P = sum(ell for ell, _ in records[0][0])

    def make_node(first, last, masks, intervals, left=None, right=None):
        survivors = prod(sum(mask) for _, mask in masks)
        width = sum(hi - lo for lo, hi in intervals)
        upper = sum(period_bound(hi - lo, period, survivors) for lo, hi in intervals)
        preparation = min(survivors, width)
        assert preparation <= upper <= width
        choice = 'unfiltered'
        score, selected_upper, selected_preparation = width + min(1, width), width, min(1, width)
        if upper + preparation < score:
            choice = 'filtered'
            score, selected_upper, selected_preparation = upper + preparation, upper, preparation
        groups = 1
        if left is not None and left.score + right.score < score:
            choice = 'split'
            score = left.score + right.score
            selected_upper = left.selected_upper + right.selected_upper
            selected_preparation = left.selected_preparation + right.selected_preparation
            groups = left.group_count + right.group_count
        return _Node(first, last, masks, intervals, width, survivors, upper,
                     preparation, score, selected_upper, selected_preparation,
                     groups, choice, left, right)

    for masks, entries in groupby(records, key=lambda x: x[0]):
        entries = list(entries)
        count = len(entries)
        intervals = _merge_intervals(sorted(entry[3] for entry in entries))
        leaves.append(make_node(position, position + count, masks, intervals))
        position += count
    nodes = len(leaves)

    def build(lo, hi):
        nonlocal nodes
        if hi - lo == 1:
            return leaves[lo]
        mid = (lo + hi) // 2
        left, right = build(lo, mid), build(mid, hi)
        masks = _union(left.masks, right.masks)
        intervals = _merge_intervals(left.intervals, right.intervals)
        nodes += 1
        return make_node(left.first, right.last, masks, intervals, left, right)

    root = build(0, len(leaves))
    # Break the self-referential closure so an earlier plan is not retained
    # until cyclic GC when another input is processed in the same interpreter.
    del build
    plans, selected = [], []

    def collect(node):
        if node.choice == 'split':
            collect(node.left)
            collect(node.right)
            return
        members = [(idx, row, 0) for _, idx, row, _ in records[node.first:node.last]]
        masks = () if node.choice == 'unfiltered' else node.masks
        modulus = 1 if node.choice == 'unfiltered' else period
        survivors = 1 if node.choice == 'unfiltered' else node.survivors
        plans.append((masks, members, node.intervals, modulus, survivors, node.width))
        selected.append({'rows': node.last - node.first, 'kind': node.choice,
                         'candidate_upper_bound': node.selected_upper,
                         'period_survivors': survivors,
                         'preparation_bound': node.selected_preparation,
                         'union_positions': node.width,
                         'intervals': len(node.intervals)})

    collect(root)
    del collect
    enumeration = sum(x['preparation_bound'] for x in selected)
    assert enumeration <= root.selected_upper <= J
    assert root.score <= J + min(1, J)
    H = max((intervals[-1][1] - intervals[0][0] - 1
             for _, _, intervals, _, _, _ in plans if intervals), default=0)
    stats = {'mode': mode, 'baseline_babies': J,
             'candidate_upper_bound': root.selected_upper,
             'enumeration_preparation_bound': enumeration,
             'declared_list_work_bound': root.score,
             'groups': len(plans), 'distinct_raw_signatures': len(leaves),
             'hierarchy_nodes': nodes, 'local_mask_cells_compiled': len(rows) * P,
             'union_mask_cells': (nodes - len(leaves)) * P,
             'period': period, 'selection': selected,
             'optimality': 'minimum candidate-bound plus residue-preparation bound among cuts of this fixed hierarchy, allowing an unfiltered option at every node; candidate counts are exact when every selected interval length is a multiple of its mask period'}
    return plans, H, root.score + isqrt(H) + 1, stats
