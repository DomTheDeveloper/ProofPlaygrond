"""Exact interval counts for quadratic-residue filters, using two partial CRT lists."""

from bisect import bisect_left
from functools import cache
from heapq import heapify, heappop, heappush
from math import isqrt, prod


@cache
def _odd_prime(value):
    return value >= 3 and value % 2 == 1 and all(
        value % d for d in range(3, isqrt(value) + 1, 2)
    )


@cache
def _allowed(ell, n_mod):
    squares = {i*i % ell for i in range((ell + 1)//2)}
    return tuple(i for i in range(ell) if (i*i - n_mod) % ell in squares)


def _half_list(group, modulus):
    entries = [0]
    for ell, residues in group:
        other = modulus // ell
        basis = other * pow(other, -1, ell)
        shifts = [(r * basis) % modulus for r in residues]
        entries = [(a + s) % modulus for a in entries for s in shifts]
    return sorted(entries)


def _group_lists(n, primes, number):
    modulus = prod(primes)
    groups = [[] for _ in range(number)]
    sizes = [1] * number
    if any(not _odd_prime(p) or n % p == 0 for p in primes):
        raise ValueError("use odd primes coprime to n")
    filters = [(p, _allowed(p, n % p)) for p in primes]
    for p, residues in sorted(filters, key=lambda f: (-len(f[1]), f[0])):
        side = min(range(number), key=sizes.__getitem__)
        groups[side].append((p, residues))
        sizes[side] *= len(residues)
    return modulus, [_half_list(group, modulus) for group in groups]


class PrefixRank:
    """Count all survivors in any integer interval. No semiprime promise needed."""

    def __init__(self, n, primes):
        self.primes = tuple(sorted(set(primes)))
        self.modulus, halves = _group_lists(n, self.primes, 2)
        self.left, self.right = sorted(halves, key=len)
        self.period_count = len(self.left) * len(self.right)
        self.entries = len(self.left) + len(self.right)
        self._below_period = self._pairs_below(self.modulus)

    def _pairs_below(self, threshold):
        if threshold <= self.left[0] + self.right[0]:
            return 0
        if threshold > self.left[-1] + self.right[-1]:
            return self.period_count
        return sum(bisect_left(self.right, threshold - v) for v in self.left)

    def _prefix(self, stop):
        periods, r = divmod(stop, self.modulus)
        return (periods * self.period_count + self._pairs_below(r)
                + self._pairs_below(self.modulus + r) - self._below_period)

    def count(self, low, high):
        """Number in the inclusive interval [low, high]. Empty intervals give zero."""
        if high < low:
            return 0
        return self._prefix(high + 1) - self._prefix(low)


def _ascending_sums(rows, columns):
    # Each row is sorted. The heap holds its next unreported sum.
    heap = [(v + columns[0], i, 0) for i, v in enumerate(rows)]
    heapify(heap)
    while heap:
        total, i, j = heappop(heap)
        yield total
        if j + 1 < len(columns):
            heappush(heap, (rows[i] + columns[j+1], i, j+1))


class StreamedRank:
    """Four CRT groups. Rank by streaming pair sums without storing half lists."""

    def __init__(self, n, primes):
        self.primes = tuple(sorted(set(primes)))
        self.modulus, groups = _group_lists(n, self.primes, 4)
        a, b, c, d = sorted(groups, key=len)
        self.up = (a, d)
        # Negative ascending sums give the descending stream of original sums.
        self.down = ([-v for v in reversed(b)], [-v for v in reversed(c)])
        self.entries = sum(map(len, groups))
        self.right_size = len(b) * len(c)
        self.period_count = len(a) * len(d) * self.right_size
        self._section_starts = sum(self._rank(j*self.modulus) for j in range(1, 4))

    def _rank(self, threshold):
        if threshold <= 0:
            return 0
        down = _ascending_sums(*self.down)
        neg = next(down, None)
        remaining = self.right_size
        total = 0
        for left in _ascending_sums(*self.up):
            while neg is not None and left - neg >= threshold:
                remaining -= 1
                neg = next(down, None)
            if remaining == 0:
                break
            total += remaining
        return total

    def _prefix(self, stop):
        periods, r = divmod(stop, self.modulus)
        if r == 0:
            return periods * self.period_count
        ranks = sum(self._rank(j*self.modulus+r) for j in range(4))
        return periods*self.period_count + ranks - self._section_starts

    def count(self, low, high):
        if high < low:
            return 0
        return self._prefix(high+1) - self._prefix(low)


def balanced_window(n):
    if n <= 1:
        raise ValueError("expected n > 1")
    return isqrt(n-1) + 1, isqrt(9*n//8)


def compress_on_window(n, low, high, primes, *, guaranteed_survivor=False):
    """Return an equivalent filter on this window, plus construction statistics.

    Set guaranteed_survivor only with a proof of full-filter existence on the
    supplied window. The balanced distinct-odd-prime half-sum is one example.
    """
    remaining = sorted(set(primes))
    if any(not _odd_prime(p) or n % p == 0 for p in remaining):
        raise ValueError("use odd primes coprime to n")
    current = PrefixRank(n, ())
    mass = current.count(low, high)
    stats = {"rank_builds": 1, "total_final_list_entries_built": current.entries,
             "largest_plan_entries": current.entries}
    while remaining and mass > int(guaranteed_survivor):
        best = None
        useful = []
        for p in remaining:
            trial = PrefixRank(n, (*current.primes, p))
            stats["rank_builds"] += 1
            stats["total_final_list_entries_built"] += trial.entries
            stats["largest_plan_entries"] = max(stats["largest_plan_entries"], trial.entries)
            count = trial.count(low, high)
            if count == mass:
                continue
            useful.append(p)
            score = (count, trial.entries, p)
            if best is None or score < best[0]:
                best = (score, trial)
        if best is None:
            break
        (mass, _, chosen), current = best
        remaining = [p for p in useful if p != chosen]
    if guaranteed_survivor and mass == 0:
        raise ValueError("the interval contradicts the supplied existence guarantee")
    return current, stats
