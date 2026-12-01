"""Exact N-only covering rows from Harvey--Hittmeir (2021), Algorithm 4.3.

The core generator uses only public N, m, and m0.  It performs exact integer
Lagrange--Gauss reduction and supplies a common finite index window.  It does
not find a large-order base or run a collision search.  Local residue masks
are attached separately through the existing hh_sieve module.

Reference: https://arxiv.org/pdf/2105.11105, Lemma 3.1, Proposition 3.3,
Algorithm 4.3 and Proposition 4.4.  All intervals in this module are half open
except the explicitly named inclusive ``domain_hi`` and ``last_p`` fields.
"""

from dataclasses import dataclass
from math import gcd, isqrt


def _ceil_div(a, b):
    return -((-a) // b)


def ceil_nth_root(n, k):
    """Least nonnegative integer r with r**k >= n, without floating point."""
    if not isinstance(n, int) or not isinstance(k, int):
        raise TypeError("integer root arguments must be integers")
    if n < 0 or k < 1:
        raise ValueError("require n>=0 and k>=1")
    lo, hi = 0, 1 << _ceil_div(n.bit_length(), k)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** k < n:
            lo = mid + 1
        else:
            hi = mid
    return lo


def covering_lambda(N, m, m0):
    """ceil(4*sqrt(N)/(m*m0)**(3/2)), computed by one integer square root."""
    numerator, denominator = 16 * N, (m * m0) ** 3
    r = isqrt(numerator // denominator)
    return r if r * r * denominator == numerator else r + 1


def _dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


@dataclass(frozen=True)
class LatticeCertificate:
    """Reduced transformed basis with its original (a,b) coordinates."""

    u: tuple
    v: tuple
    u_ab: tuple
    v_ab: tuple
    determinant: int
    reductions: int
    swaps: int


def lattice_row(N, m, m0, sigma, sigma0):
    """Return a shortest stationary vector and an exact Gauss certificate.

    Ties: preserve order when lengths tie; stop at |2<u,v>| <= ||u||²;
    otherwise round <u,v>/||u||² to the nearest integer, ties toward +infinity.
    The returned first vector has its first nonzero transformed coordinate
    positive.  In particular a>=0, and a=0 implies b>0.
    """
    if not all(isinstance(x, int) for x in (N, m, m0, sigma, sigma0)):
        raise TypeError("lattice arguments must be integers")
    if N <= 2 or m < 1 or m0 < 1 or sigma0 < 1:
        raise ValueError("require N>2 and positive m,m0,sigma0")
    if gcd(N, m) != 1 or gcd(sigma, m) != 1:
        raise ValueError("require gcd(N,m)=gcd(sigma,m)=1")
    gamma = 0 if m == 1 else N * pow(sigma * sigma, -1, m) % m
    u, v = (N, m0 * (sigma0 * sigma0 * gamma - N)), (0, m0 * sigma0 * sigma0 * m)
    u_ab, v_ab = (1, gamma), (0, m)
    reductions = swaps = 0
    while True:
        if _dot(v, v) < _dot(u, u):
            u, v, u_ab, v_ab = v, u, v_ab, u_ab
            swaps += 1
        A, C = _dot(u, u), _dot(u, v)
        if 2 * abs(C) <= A:
            break
        q = (2 * C + A) // (2 * A)
        v = (v[0] - q * u[0], v[1] - q * u[1])
        v_ab = (v_ab[0] - q * u_ab[0], v_ab[1] - q * u_ab[1])
        reductions += 1
    if u[0] < 0 or (u[0] == 0 and u[1] < 0):
        u, u_ab = tuple(-x for x in u), tuple(-x for x in u_ab)
    certificate = LatticeCertificate(u, v, u_ab, v_ab,
                                     N * m * m0 * sigma0 * sigma0,
                                     reductions, swaps)
    return u_ab[0], u_ab[1], gamma, certificate


@dataclass(frozen=True)
class CoverRow:
    N: int
    a: int
    b: int
    m: int
    m0: int
    sigma: int
    sigma0: int
    next_sigma0: int
    gamma: int
    tau0: int
    canonical_tau: int
    tau: int
    step: int
    domain_lo: int
    domain_hi: int
    first_p: int
    last_p: int
    empty_cell: bool
    raw_empty_cell: bool
    axis_index_window: tuple | None
    lattice: LatticeCertificate

    @property
    def j(self):
        return self.tau


@dataclass(frozen=True)
class CoverageBatch:
    N: int
    m: int
    m0: int
    lambda_: int
    window: tuple
    rows: tuple
    metadata: dict

    def prepare_rows(self, index):
        """Attach reusable hh_sieve flags; retain each actual offset j as tau.

        The separately imported adapter supports a=0 or b=0.  It does not
        weaken hh_sieve.prepare's existing nonzero-coefficient contract.
        """
        from hh_sieve import weighted_residue_mask
        skipped = tuple(ell for ell in index.flags if self.m % ell == 0)
        return tuple(PreparedCoverRow(
            row.N, row.a, row.b, row.m, row.sigma, row.tau, row.step,
            index, tuple((ell, weighted_residue_mask(row.N, row.a, row.b, ell, index))
                         for ell in index.flags if ell not in skipped), skipped, row)
                     for row in self.rows)


class CoverageLimitError(ValueError):
    """An explicit row limit prevented a complete cover; no partial result."""


def generate_cover(N, *, m=1, m0=None, max_rows=None, max_intervals=None, skip_empty=False):
    """Generate a complete cover of every integer factor 1<p<sqrt(N).

    Inputs contain no factor information.  Default m0=ceil(N**(1/5)) is a
    simple exponent-scale choice, not the paper's log-optimized parameters.
    gcd(N,m) must be one; a caller can extract a nontrivial gcd beforehand.
    ``max_rows`` and ``max_intervals`` raise instead of returning an incomplete
    cover.  The interval cap is checked during interval construction. Optional
    empty-cell pruning uses public residue intervals alone and excludes p=1.
    """
    if not isinstance(N, int) or not isinstance(m, int):
        raise TypeError("N and m must be integers")
    if N <= 2 or m < 1:
        raise ValueError("require N>2 and m>=1")
    if gcd(N, m) != 1:
        raise ValueError("require gcd(N,m)=1; extract a proper gcd first")
    if m0 is None:
        m0 = ceil_nth_root(N, 5)
    if not isinstance(m0, int) or m0 < 1:
        raise ValueError("m0 must be a positive integer")
    if max_rows is not None and (not isinstance(max_rows, int) or max_rows < 0):
        raise ValueError("max_rows must be a nonnegative integer or None")
    if max_intervals is not None and (not isinstance(max_intervals, int) or max_intervals < 0):
        raise ValueError("max_intervals must be a nonnegative integer or None")
    if not isinstance(skip_empty, bool):
        raise TypeError("skip_empty must be boolean")
    lam, step, limit = covering_lambda(N, m, m0), m * m, isqrt(N - 1)
    window = (0, 2 * lam + 1)
    intervals = []
    sigma0 = 1
    while sigma0 <= limit:
        if max_intervals is not None and len(intervals) >= max_intervals:
            raise CoverageLimitError(f"complete cover exceeds max_intervals={max_intervals}")
        next_sigma0 = sigma0 + _ceil_div(sigma0, m0)
        intervals.append((sigma0, next_sigma0))
        sigma0 = next_sigma0
    rows = []
    unit_count = raw_empty = empty = skipped_count = reductions = swaps = 0
    for sigma in range(1, m + 1):
        if gcd(sigma, m) != 1:
            continue
        unit_count += 1
        for sigma0, next_sigma0 in intervals:
            raw_first = sigma0 + ((sigma - sigma0) % m)
            lo = max(2, sigma0)
            first = lo + ((sigma - lo) % m)
            hi = min(next_sigma0 - 1, limit)
            last = hi - ((hi - sigma) % m)
            raw_empty_cell, empty_cell = raw_first >= next_sigma0, first > hi
            raw_empty += raw_empty_cell
            empty += empty_cell
            if skip_empty and empty_cell:
                skipped_count += 1
                continue
            if max_rows is not None and len(rows) >= max_rows:
                raise CoverageLimitError(f"complete cover exceeds max_rows={max_rows}")
            a, b, gamma, lattice = lattice_row(N, m, m0, sigma, sigma0)
            tau0 = (a * N + b * sigma0 * sigma0) // (sigma0 * step)
            tau = 0 if m == 1 else (a * N * pow(sigma, -1, step) + b * sigma) % step
            j = step * (tau0 - lam) + tau
            axis_window = None
            if a == 0:
                # Gauss sign normalization gives b>0; the endpoints are the
                # first/last integers in this public residue cell, not factors.
                lo_i = max(0, _ceil_div(b * first - j, step))
                hi_i = min(window[1], (b * last - j) // step + 1)
                axis_window = (lo_i, max(lo_i, hi_i)) if not empty_cell else (0, 0)
            rows.append(CoverRow(N, a, b, m, m0, sigma, sigma0, next_sigma0,
                                 gamma, tau0, tau, j, step, lo, hi, first,
                                 last, empty_cell, raw_empty_cell, axis_window, lattice))
            reductions += lattice.reductions
            swaps += lattice.swaps
    axes = [row for row in rows if row.a == 0]
    metadata = {
        "complete": True,
        "construction_inputs": ("N", "m", "m0", "max_rows", "max_intervals", "skip_empty"),
        "known_factors_used": False,
        "interval_count": len(intervals),
        "unit_residue_count": unit_count,
        "unpruned_row_count": unit_count * len(intervals),
        "emitted_row_count": len(rows),
        "raw_empty_residue_cells": raw_empty,
        "empty_residue_cells_below_sqrtN": empty,
        "skipped_empty_cells": skipped_count,
        "skip_empty": skip_empty,
        "axis_a_zero_rows": len(axes),
        "axis_b_zero_rows": sum(row.b == 0 for row in rows),
        "axis_sigma0_min": min((row.sigma0 for row in axes), default=None),
        "axis_sigma0_max": max((row.sigma0 for row in axes), default=None),
        "axis_useful_index_positions": sum(hi - lo for row in axes
                                            for lo, hi in (row.axis_index_window,)),
        "gauss_reductions": reductions,
        "gauss_swaps": swaps,
        "common_index_window": window,
        "common_step": step,
        "maximum_candidate_p": limit,
        "tie_convention": "strict norm swap; stop at 2|dot|<=norm²; nearest quotient ties toward +infinity; first nonzero coordinate positive",
        "scope": "N-only covering rows, not order-base construction or an exponent improvement",
    }
    return CoverageBatch(N, m, m0, lam, window, tuple(rows), metadata)


@dataclass(frozen=True)
class PreparedCoverRow:
    """Collision-compatible row, including the axis cases allowed by HH."""

    N: int
    a: int
    b: int
    m: int
    sigma: int
    tau: int
    step: int
    index: object
    masks: tuple
    skipped_primes: tuple
    spec: CoverRow

    @property
    def canonical_tau(self):
        return self.spec.canonical_tau

    def accepts(self, u):
        return ((u - self.tau) % self.step == 0
                and all(mask[u % ell] for ell, mask in self.masks))

    def candidates(self, i_start, i_stop):
        from hh_sieve import Candidate
        if not isinstance(i_start, int) or not isinstance(i_stop, int):
            raise TypeError("index endpoints must be integers")
        if i_stop < i_start:
            raise ValueError("invalid half-open interval")
        for i in range(i_start, i_stop):
            u = self.tau + self.step * i
            if all(mask[u % ell] for ell, mask in self.masks):
                yield Candidate(i, u)

    def recover(self, u):
        """Exact proper integer split; neither factor needs to be prime."""
        if self.a == 0 or self.b == 0:
            coefficient = self.b if self.a == 0 else self.a
            if coefficient == 0 or u % coefficient:
                return None
            factor = u // coefficient
            if 1 < factor < self.N and self.N % factor == 0:
                return tuple(sorted((factor, self.N // factor)))
            return None
        discriminant = u * u - 4 * self.a * self.b * self.N
        if discriminant < 0:
            return None
        d = isqrt(discriminant)
        if d * d != discriminant or (u + d) % 2:
            return None
        roots = ((u + d) // 2, (u - d) // 2)
        for x, y in (roots, roots[::-1]):
            if x % self.a or y % self.b:
                continue
            q, p = x // self.a, y // self.b
            if p > 1 and q > 1 and p * q == self.N and self.a * q + self.b * p == u:
                return tuple(sorted((p, q)))
        return None


def cost_record(cover, *, distinct_inputs=1, elapsed=None, index=None, peak_bytes=None):
    """Six-part ledger; input-specific row generation is never preprocessing."""
    if distinct_inputs < 1:
        raise ValueError("distinct_inputs must be positive")
    elapsed = {} if elapsed is None else elapsed
    R, T = len(cover.rows), cover.metadata["interval_count"]
    C = cover.metadata["unpruned_row_count"]
    # Every initial transformed coordinate has absolute value below B_bound;
    # the standard Gauss complexity uses log(B), not unit-cost big integers.
    B_bound = 2 + cover.N + cover.m0 * cover.N + cover.m0 * cover.m * (isqrt(cover.N) + 1) ** 2
    E_bits = max((B_bound.bit_length(), *(ell.bit_length() for ell in index.flags))) if index is not None else B_bound.bit_length()
    result = {
        "model": "classical bit operations; standard exact two-dimensional Gauss reduction",
        "parameters": {"N_bits": cover.N.bit_length(), "m": cover.m, "m0": cover.m0,
                       "R_rows": R, "C_inspected_cells": C, "T_intervals": T,
                       "J_common_window": cover.window[1],
                       "log2_B_upper": B_bound.bit_length(), "E_mask_operand_bits": E_bits,
                       "Q_distinct_inputs": distinct_inputs},
        "T_build": {"bound": "zero for core generation; reusable square flags O(sum_ell ell*(log ell)^2) bit operations when included",
                    "seconds": elapsed.get("build")},
        "T_setup": {"bound": "O(m*(log(2m))^2 + (C+T)*(log B)^2 + (R+1)*(log B)^3) for generation, C=phi(m)*T inspected cells; adapter O(R*sum_ell(E^2 + ell*(log ell)^2)) with conservative schoolbook arithmetic",
                    "generation_seconds": elapsed.get("generation"),
                    "adapter_seconds": elapsed.get("adapter")},
        "T_online": {"bound": "separate consumer collision ledger; includes base/order guard and all candidate work",
                     "seconds": elapsed.get("online")},
        "T_verify": {"bound": "independent validation reported here; exact candidate recovery O(E^2*log E) per attempt is included in the consumer's internal ledger",
                     "seconds": elapsed.get("verify")},
        "S_index": {"bound": "no factor-answer index; optional square-flag payload sum_ell ell bytes",
                    "payload_bytes": None if index is None else index.payload_bytes,
                    "python_resident_bytes": None if index is None else index.resident_bytes},
        "S_peak": {"bound": "O((R+T)*log B) bits for materialized certificates, plus local masks and consumer workspace",
                   "python_traced_peak_bytes": peak_bytes},
        "amortization": {"formula": "T_build/Q + sum_input(T_generation+T_adapter+T_online+T_verify)/Q",
                         "seconds_per_distinct_input": None},
        "scope": "Complete N-only finite cover; no new factoring exponent or efficient deterministic base-finding implementation is claimed.",
    }
    names = ("build", "generation", "adapter", "online", "verify")
    if all(elapsed.get(name) is not None for name in names):
        result["amortization"]["seconds_per_distinct_input"] = sum(elapsed[name] for name in names) / distinct_inputs
    return result
