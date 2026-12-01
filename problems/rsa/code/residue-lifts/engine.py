#!/usr/bin/env python3
"""Exact local sum constraints and three complete interval-reporting algorithms.

All query inputs are public: N, moduli, and integer interval endpoints.  For the
exact unit-product interpretation gcd(N, product(moduli)) must be one.  A modular
survivor is never itself reported as a factorization.  Standard library only.
"""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from heapq import heapify, heappop, heappush
from math import gcd, isqrt, prod
import sys
from typing import Iterator


def _interval(low: int, high: int) -> None:
    if low < 0 or high < low:
        raise ValueError("Require 0 <= low <= high, with both endpoints inclusive")


@dataclass(frozen=True, slots=True)
class SharedIndex:
    moduli: tuple[int, ...]
    squares: tuple[bytes, ...]
    even_inverses: tuple[tuple[tuple[int, int], ...], ...]

    @classmethod
    def build(cls, moduli: tuple[int, ...]) -> "SharedIndex":
        if not moduli or any(m < 2 for m in moduli):
            raise ValueError("Use a nonempty collection of moduli >= 2")
        if any(gcd(a, b) != 1 for i, a in enumerate(moduli) for b in moduli[:i]):
            raise ValueError("Moduli must be pairwise coprime")
        squares, inverses = [], []
        for m in moduli:
            flags = bytearray(m)
            for a in range(m):
                flags[a * a % m] = 1
            squares.append(bytes(flags))
            inverses.append(tuple((a, pow(a, -1, m)) for a in range(m)
                                  if gcd(a, m) == 1) if m % 2 == 0 else ())
        return cls(tuple(moduli), tuple(squares), tuple(inverses))

    @property
    def period(self) -> int:
        return prod(self.moduli)

    def prepare(self, n: int) -> "Rows":
        if n < 1 or gcd(n, self.period) != 1:
            raise ValueError("N must be positive and coprime to the period")
        values, flags = [], []
        for m, squares, inverses in zip(self.moduli, self.squares, self.even_inverses):
            r = n % m
            if m % 2:
                # Over an odd ring, division by two is invertible.  With unit
                # r, the roots obtained from a square discriminant are units.
                row = tuple(s for s in range(m) if squares[(s * s - 4 * r) % m])
            else:
                # A discriminant square modulo 2^e alone is insufficient.
                # Direct unit parametrization is exact for every even modulus.
                row = tuple(sorted({(a + r * inv) % m for a, inv in inverses}))
            marks = bytearray(m)
            for s in row:
                marks[s] = 1
            values.append(row)
            flags.append(bytes(marks))
        return Rows(n, self.moduli, tuple(values), tuple(flags))

    def raw_payload_bytes(self) -> int:
        """Actual square-flag bytes plus a documented packed inverse payload."""
        return sum(map(len, self.squares)) + sum(
            2 * len(row) * max(1, (m.bit_length() + 7) // 8)
            for m, row in zip(self.moduli, self.even_inverses))


@dataclass(frozen=True, slots=True)
class Rows:
    n: int
    moduli: tuple[int, ...]
    values: tuple[tuple[int, ...], ...]
    flags: tuple[bytes, ...]

    @property
    def period(self) -> int:
        return prod(self.moduli)

    @property
    def full_residue_count(self) -> int:
        return prod(map(len, self.values))

    def accepts(self, s: int) -> bool:
        return all(row[s % m] for m, row in zip(self.moduli, self.flags))


@dataclass(frozen=True, slots=True)
class Scalar:
    rows: Rows
    order: tuple[int, ...]

    @classmethod
    def prepare(cls, rows: Rows) -> "Scalar":
        order = tuple(sorted(range(len(rows.moduli)),
                             key=lambda i: len(rows.values[i]) / rows.moduli[i]))
        return cls(rows, order)

    def candidates(self, low: int, high: int) -> Iterator[int]:
        """Increasing output, using the sparsest local row as a small wheel."""
        _interval(low, high)
        first, *other = self.order
        m, vals = self.rows.moduli[first], self.rows.values[first]
        checks = tuple((self.rows.moduli[i], self.rows.flags[i]) for i in other)
        if len(vals) == 1:
            start = low + (vals[0] - low) % m
            for s in range(start, high + 1, m):
                for modulus, row in checks:
                    if not row[s % modulus]:
                        break
                else:
                    yield s
            return
        for quotient in range(low // m, high // m + 1):
            offset = quotient * m
            left = bisect_left(vals, low - offset)
            right = bisect_right(vals, high - offset)
            for j in range(left, right):
                s = offset + vals[j]
                for modulus, row in checks:
                    if not row[s % modulus]:
                        break
                else:
                    yield s


@dataclass(frozen=True, slots=True)
class Segmented:
    rows: Rows
    width: int
    tiles: tuple[tuple[int, int], ...]

    @classmethod
    def prepare(cls, rows: Rows, width: int = 4096) -> "Segmented":
        if width < 1:
            raise ValueError("Block width must be positive")
        tiles = []
        for i in sorted(range(len(rows.moduli)),
                        key=lambda j: len(rows.values[j]) / rows.moduli[j]):
            m, vals = rows.moduli[i], rows.values[i]
            pattern = sum(1 << a for a in vals)
            repeats = (width + 2 * m - 2) // m
            multiplier = ((1 << (m * repeats)) - 1) // ((1 << m) - 1)
            tiles.append((m, pattern * multiplier))
        return cls(rows, width, tuple(tiles))

    def candidates(self, low: int, high: int) -> Iterator[int]:
        _interval(low, high)
        first = low
        while first <= high:
            count = min(self.width, high - first + 1)
            mask = (1 << count) - 1
            for m, tile in self.tiles:
                mask &= tile >> (first % m)
                if not mask:
                    break
            while mask:
                bit = mask & -mask
                yield first + bit.bit_length() - 1
                mask ^= bit
            first += count


def _combine(moduli: list[int], rows: list[tuple[int, ...]]) -> tuple[int, list[int]]:
    """Materialize one half only. Intermediate output sizes are charged."""
    modulus, values = 1, [0]
    for m, residues in zip(moduli, rows):
        inverse = pow(modulus, -1, m)
        values = [a + modulus * (((r - a) * inverse) % m)
                  for a in values for r in residues]
        modulus *= m
    return modulus, values


@dataclass(frozen=True, slots=True)
class SplitCRT:
    rows: Rows
    a_modulus: int
    b_modulus: int
    alpha: tuple[int, ...]
    beta: tuple[int, ...]
    component_groups: tuple[tuple[int, ...], tuple[int, ...]]

    @classmethod
    def prepare(cls, rows: Rows) -> "SplitCRT":
        # Balance actual row counts rather than modulus products. This is a
        # heuristic partition; the correctness theorem applies to any split.
        groups: list[list[int]] = [[], []]
        counts = [1, 1]
        for i in sorted(range(len(rows.moduli)), key=lambda j: len(rows.values[j]), reverse=True):
            group = 0 if counts[0] <= counts[1] else 1
            groups[group].append(i)
            counts[group] *= len(rows.values[i])
        halves = [_combine([rows.moduli[i] for i in group],
                           [rows.values[i] for i in group]) for group in groups]
        if len(halves[0][1]) > len(halves[1][1]):
            halves.reverse()
            groups.reverse()
        (a, x), (b, y) = halves
        period = a * b
        # Python defines inverse mod 1 as zero, which covers an empty half.
        alpha_scale, beta_scale = b * pow(b, -1, a), a * pow(a, -1, b)
        alpha = tuple((v * alpha_scale) % period for v in x)
        beta = tuple(sorted((v * beta_scale) % period for v in y))
        return cls(rows, a, b, alpha, beta,
                   tuple(tuple(rows.moduli[i] for i in group) for group in groups))

    def _ranges(self, lo: int, hi: int):
        """Beta-index intervals for one target interval inside a period."""
        period = self.rows.period
        for alpha in self.alpha:
            for carry in (0, period):
                left = bisect_left(self.beta, lo + carry - alpha)
                right = bisect_right(self.beta, hi + carry - alpha)
                if left < right:
                    yield alpha, carry, left, right

    def candidates_unordered(self, low: int, high: int) -> Iterator[int]:
        """Output-sensitive range reporting; no full Cartesian product index."""
        _interval(low, high)
        period = self.rows.period
        for quotient in range(low // period, high // period + 1):
            offset = quotient * period
            lo, hi = max(0, low - offset), min(period - 1, high - offset)
            for alpha, carry, left, right in self._ranges(lo, hi):
                for j in range(left, right):
                    yield offset + alpha + self.beta[j] - carry

    def candidates(self, low: int, high: int) -> Iterator[int]:
        """Increasing output using a heap, with O(log(number of streams)) per hit.

        Periods are processed in order; crossing boundaries and arbitrarily
        wide finite intervals are supported without retaining all periods.
        """
        _interval(low, high)
        period = self.rows.period
        for quotient in range(low // period, high // period + 1):
            offset = quotient * period
            lo, hi = max(0, low - offset), min(period - 1, high - offset)
            heap = [(alpha + self.beta[left] - carry, alpha, carry, left, right)
                    for alpha, carry, left, right in self._ranges(lo, hi)]
            heapify(heap)
            while heap:
                value, alpha, carry, j, right = heappop(heap)
                yield offset + value
                j += 1
                if j < right:
                    heappush(heap, (alpha + self.beta[j] - carry,
                                    alpha, carry, j, right))


def decode_sum(n: int, s: int) -> tuple[int, int] | None:
    delta = s * s - 4 * n
    if delta < 0:
        return None
    d = isqrt(delta)
    if d * d != delta or (s + d) % 2:
        return None
    p, q = (s + d) // 2, (s - d) // 2
    return (p, q) if p > q > 1 and p * q == n else None


def factor_in_interval(n: int, low: int, high: int, shared: SharedIndex,
                       method: str = "segmented", max_candidates: int | None = None):
    """Exact witness or explicit unknown; no factor labels enter this function.

    The optional budget counts emitted candidates subjected to an exact square
    test, not local loops, setup, or bit operations. All are separate costs.
    A complete interval search proves absence only in that supplied interval.
    """
    _interval(low, high)
    if n < 3 or max_candidates is not None and max_candidates < 0:
        raise ValueError("N >= 3 and a nonnegative optional budget are required")
    divisor = gcd(n, shared.period)
    if 1 < divisor < n:
        return {"status": "factored", "factors": sorted((divisor, n // divisor), reverse=True),
                "source": "public_period_gcd", "candidates_tested": 0}
    if divisor != 1:
        return {"status": "unknown", "reason": "N_not_a_unit_and_period_gcd_is_trivial",
                "candidates_tested": 0}
    rows = shared.prepare(n)
    factory = {"scalar": Scalar, "segmented": Segmented, "split_crt": SplitCRT}
    prepared = factory[method].prepare(rows)
    tested = 0
    iterator = prepared.candidates(low, high)
    # A budget zero does not start a potentially expensive generator query.
    if max_candidates == 0:
        return {"status": "unknown", "reason": "candidate_budget", "candidates_tested": 0}
    for s in iterator:
        factors = decode_sum(n, s)
        tested += 1
        if factors is not None:
            return {"status": "factored", "factors": list(factors), "sum": s,
                    "source": "exact_discriminant", "candidates_tested": tested}
        if max_candidates is not None and tested >= max_candidates:
            return {"status": "unknown", "reason": "candidate_budget", "candidates_tested": tested}
    return {"status": "unknown", "reason": "no_factorization_in_supplied_interval",
            "candidates_tested": tested}


def retained_bytes(obj, seen=None) -> int:
    """Recursive retained-object count, deduplicated by identity (CPython-specific)."""
    if seen is None:
        seen = set()
    if id(obj) in seen:
        return 0
    seen.add(id(obj))
    total = sys.getsizeof(obj)
    if isinstance(obj, dict):
        total += sum(retained_bytes(k, seen) + retained_bytes(v, seen) for k, v in obj.items())
    elif isinstance(obj, (tuple, list, set, frozenset)):
        total += sum(retained_bytes(v, seen) for v in obj)
    elif hasattr(obj, "__slots__"):
        total += sum(retained_bytes(getattr(obj, name), seen) for name in obj.__slots__)
    return total
