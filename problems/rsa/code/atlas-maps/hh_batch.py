"""Share exact residue predicates across weighted-sum rows.

This module batches finite index filtering. It does not implement modular
collision product trees, an HH factor search, or an improved factoring bound.
Raw grouping shares identical index masks. Aligned grouping rotates masks to
their centers and scans only the UNION of shifted row intervals, never gaps.
"""

from bisect import bisect_left
from dataclasses import dataclass
from itertools import groupby
from math import prod

from hh_sieve import Candidate, build_index


@dataclass(frozen=True)
class BatchIndex:
    residue_index: object
    primes: tuple
    modulus: int
    crt_coefficients: tuple


def build_batch_index(primes=(3, 5, 7, 11)):
    """Reusable square flags and CRT coefficients for a fixed prime set."""
    index = build_index(primes)
    primes = tuple(index.flags)
    modulus = prod(primes)
    coefficients = tuple((modulus // ell) * pow(modulus // ell, -1, ell)
                         for ell in primes)
    return BatchIndex(index, primes, modulus, coefficients)


@dataclass(frozen=True)
class LocalMask:
    prime: int
    mask: bytes
    t: int
    c: int
    mode: str


def normalized_masks(row, index):
    """Masks on i, with t=tau/step and c=4*a*b*N/step**2 modulo ell.

    A skipped prime has the all-pass mask. Generic discriminants give
    QR((i+t)**2-c); exact existing row masks handle every degenerate case.
    """
    result = []
    row_masks = dict(row.masks)
    for ell in index.primes:
        if ell not in row.index.flags:
            raise ValueError("every batch prime must occur in every row's index")
        if row.step % ell == 0:
            result.append(LocalMask(ell, bytes([1]) * ell, 0, 0, "redundant"))
            continue
        inverse = pow(row.step, -1, ell)
        t = row.tau * inverse % ell
        c = 4 * row.a * row.b * row.N * inverse * inverse % ell
        if row.a * row.b * row.N % ell:
            flags = index.residue_index.flags[ell]
            mask = bytes(flags[((i + t) ** 2 - c) % ell] for i in range(ell))
            mode = "generic"
        else:
            source = row_masks[ell]
            mask = bytes(source[(row.tau + row.step * i) % ell] for i in range(ell))
            mode = "degenerate"
        result.append(LocalMask(ell, mask, t, c, mode))
    return tuple(result)


def _union(intervals):
    merged = []
    for start, stop in sorted(intervals):
        if stop <= start:
            continue
        if merged and start <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], stop))
        else:
            merged.append((start, stop))
    return tuple(merged)


@dataclass(frozen=True)
class MaskGroup:
    signature: tuple
    row_ids: tuple
    intervals: tuple

    @property
    def scan_positions(self):
        return sum(stop - start for start, stop in self.intervals)

    @property
    def envelope_positions(self):
        return self.intervals[-1][1] - self.intervals[0][0] if self.intervals else 0


@dataclass(frozen=True)
class BatchPlan:
    rows: tuple
    i_start: int
    i_stop: int
    index: BatchIndex
    strategy: str
    phases: tuple
    groups: tuple
    modes: dict

    def scan(self):
        """Return shared sorted index lists; no row-candidate expansion here."""
        lists, mask_tests = [], 0
        for group in self.groups:
            active = tuple((ell, mask) for ell, mask in group.signature if 0 in mask)
            accepted = []
            for start, stop in group.intervals:
                for k in range(start, stop):
                    for ell, mask in active:
                        mask_tests += 1
                        if not mask[k % ell]:
                            break
                    else:
                        accepted.append(k)
            lists.append(tuple(accepted))
        slices = [None] * len(self.rows)
        for group_id, group in enumerate(self.groups):
            accepted = lists[group_id]
            for row_id in group.row_ids:
                phase = self.phases[row_id]
                left = bisect_left(accepted, self.i_start + phase)
                right = bisect_left(accepted, self.i_stop + phase)
                slices[row_id] = (group_id, left, right)
        return BatchResult(self, tuple(lists), tuple(slices), mask_tests)


def prepare_batch(rows, i_start, i_stop, *, index=None, strategy="raw"):
    """Prepare individual, raw-grouped, or phase-aligned finite filtering.

    Groups may contain different steps and inputs. Configured prime coverage is
    common to all rows. The independent strategy repeats exactly the same mask
    scanner once per row, providing a controlled query-work comparator.
    """
    if strategy not in ("individual", "raw", "aligned"):
        raise ValueError("strategy must be individual, raw, or aligned")
    if not isinstance(i_start, int) or not isinstance(i_stop, int) or i_stop < i_start:
        raise ValueError("require integer half-open endpoints with start <= stop")
    rows = tuple(rows)
    if index is None:
        index = build_batch_index(tuple(rows[0].index.flags) if rows else ())
    phases, records, modes = [], [], {"generic": 0, "degenerate": 0, "redundant": 0}
    for row_id, row in enumerate(rows):
        masks = normalized_masks(row, index)
        for local in masks:
            modes[local.mode] += 1
        if strategy == "aligned":
            phase = sum(local.t * coefficient for local, coefficient
                        in zip(masks, index.crt_coefficients)) % index.modulus
            signature = tuple((local.prime, bytes(local.mask[(k - local.t) % local.prime]
                                                  for k in range(local.prime)))
                              for local in masks)
        else:
            phase = 0
            signature = tuple((local.prime, local.mask) for local in masks)
        phases.append(phase)
        records.append((signature, row_id))
    if strategy == "individual":
        grouped = [((signature, row_id), [(signature, row_id)])
                   for signature, row_id in records]
    else:
        # Sorting gives deterministic comparison bounds; no hash-table assumption.
        records.sort(key=lambda record: record[0])
        grouped = [(key, list(items)) for key, items in groupby(records, key=lambda r: r[0])]
    groups = []
    for _, items in grouped:
        signature = items[0][0]
        row_ids = tuple(row_id for _, row_id in items)
        intervals = _union((i_start + phases[r], i_stop + phases[r]) for r in row_ids)
        groups.append(MaskGroup(signature, row_ids, intervals))
    return BatchPlan(rows, i_start, i_stop, index, strategy, tuple(phases), tuple(groups), modes)


@dataclass(frozen=True)
class BatchResult:
    plan: BatchPlan
    group_indices: tuple
    row_slices: tuple
    mask_tests: int

    def row_indices(self, row_id):
        group_id, left, right = self.row_slices[row_id]
        accepted = self.group_indices[group_id]
        phase = self.plan.phases[row_id]
        for position in range(left, right):
            yield accepted[position] - phase

    def candidates(self):
        for row_id, row in enumerate(self.plan.rows):
            for i in self.row_indices(row_id):
                yield row_id, Candidate(i, row.tau + row.step * i)

    def recover(self):
        """Expand row-candidate incidences and verify each exactly, including misses."""
        for row_id, candidate in self.candidates():
            yield row_id, candidate, self.plan.rows[row_id].recover(candidate.u)

    def statistics(self):
        return {
            "rows": len(self.plan.rows), "groups": len(self.plan.groups),
            "window_length": self.plan.i_stop - self.plan.i_start,
            "individual_scan_positions": len(self.plan.rows) * (self.plan.i_stop - self.plan.i_start),
            "union_scan_positions": sum(g.scan_positions for g in self.plan.groups),
            "envelope_scan_positions": sum(g.envelope_positions for g in self.plan.groups),
            "merged_intervals": sum(len(g.intervals) for g in self.plan.groups),
            "predicate_checks": self.mask_tests,
            "shared_group_candidates": sum(map(len, self.group_indices)),
            "row_candidate_incidences": sum(right - left for _, left, right in self.row_slices),
            "phase_min": min(self.plan.phases, default=0),
            "phase_max": max(self.plan.phases, default=0),
        }


def cost_record(plan, result, *, elapsed=None, peak_bytes=None, distinct_inputs=None):
    """Six-part ledger. Recovery is charged per expanded row-candidate incidence."""
    elapsed = elapsed or {}
    stats = result.statistics()
    q = len({row.N for row in plan.rows}) if distinct_inputs is None else distinct_inputs
    operands = [plan.i_start, plan.i_stop, plan.index.modulus, *plan.index.primes, *plan.phases]
    for group in plan.groups:
        for start, stop in group.intervals:
            operands.extend((start, stop))
    for row in plan.rows:
        operands.extend((row.N, row.a, row.b, row.m, row.sigma, row.step, row.tau,
                         4 * row.a * row.b * row.N))
        for i in (plan.i_start, plan.i_stop):
            u = row.tau + row.step * i
            operands.extend((u, u * u, u * u - 4 * row.a * row.b * row.N))
    L = max((abs(x).bit_length() for x in operands), default=1)
    return {
        "model": "classical bit operations with conservative schoolbook bounds; deterministic sorting",
        "parameters": {**stats, "L_operand_bits": L, "F_primes": len(plan.index.primes),
                       "P_total_mask_length": sum(plan.index.primes),
                       "CRT_modulus": plan.index.modulus, "Q_distinct_inputs": q},
        "T_build": {"bound": "O(sum_ell ell*(log ell)^2 + F*L^3) for reusable flags and CRT coefficients",
                    "seconds": elapsed.get("build")},
        "T_setup": {"bound": "O(R*(F+1)*L^3 + R*P*(L^2+log(2R))) including row preparation and sorting (conservative)",
                    "seconds": elapsed.get("setup")},
        "T_online": {"bound": "O((F+1)*W*L^2 + R*L*log(2+W)); W is union scan positions",
                     "seconds": elapsed.get("query")},
        "T_verify": {"bound": "O(C*L^2*log(2L)); C is expanded row-candidate incidences",
                     "seconds": elapsed.get("verify")},
        "S_index": {"bound": "O(P+F*L) bytes; retained square flags and CRT coefficients",
                    "square_flag_payload_bytes": plan.index.residue_index.payload_bytes,
                    "CRT_coefficients_count": len(plan.index.crt_coefficients)},
        "S_peak": {"bound": "O(R*(L+P)+G*P+K*L) bytes; K shared group candidates; add C*L if expanded outputs retained",
                   "python_traced_peak_bytes": peak_bytes},
        "amortization": {"formula": "T_build/Q + sum_input(T_setup+T_online+T_verify)/Q",
                         "seconds_per_distinct_input": (sum(elapsed.get(k, 0) for k in ("build", "setup", "query", "verify")) / q
                                                        if q and all(k in elapsed for k in ("build", "setup", "query", "verify")) else None)},
        "scope": "shared finite predicate evaluation; C recovery work remains; no modular collision tree or factoring exponent claim",
    }
