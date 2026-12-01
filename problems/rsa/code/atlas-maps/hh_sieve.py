"""Exact weighted-sum residue attachment; this is not a Harvey--Hittmeir solver.

For a declared stationary row, u = a*q + b*p lies in one progression modulo
m**2.  Fresh prime masks are necessary local conditions on that row.  They
depend on its coefficients and cannot be reused as a universal baby-step mask.
All intervals are finite and half open.  Recovery supports signed coefficients.
"""

from dataclasses import dataclass
from math import gcd, isqrt
import sys


DEFAULT_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def _odd_prime(n):
    return (isinstance(n, int) and n >= 3 and n % 2 == 1
            and all(n % d for d in range(3, isqrt(n) + 1, 2)))


@dataclass(frozen=True)
class ResidueIndex:
    """Reusable square flags, one byte per residue of each validated odd prime."""

    flags: dict

    @property
    def payload_bytes(self):
        return sum(map(len, self.flags.values()))

    @property
    def resident_bytes(self):
        """Reachable object sizes via getsizeof, including instance dictionary.

        Shared interned prime keys are counted here; this is not process RSS.
        """
        return (sys.getsizeof(self) + sys.getsizeof(self.__dict__)
                + sum(sys.getsizeof(k) for k in self.__dict__)
                + sys.getsizeof(self.flags)
                + sum(sys.getsizeof(p) + sys.getsizeof(f)
                      for p, f in self.flags.items()))


def build_index(primes=DEFAULT_PRIMES):
    """Build reusable flags; no factor answers or input-specific data are stored."""
    flags = {}
    for ell in dict.fromkeys(primes):
        if not _odd_prime(ell):
            raise ValueError("square-flag moduli must be odd primes")
        row = bytearray(ell)
        for x in range(ell):
            row[x * x % ell] = 1
        flags[ell] = bytes(row)
    return ResidueIndex(flags)


def weighted_residue_mask(N, a, b, ell, index=None):
    """Exact mask of {a*y+b*x : x*y=N} over F_ell, including zero cases.

    When a*b is nonzero modulo ell the discriminant-square test is equivalent.
    Degenerate coefficients require the explicit branches below: a square
    discriminant alone can admit impossible residues when a*b vanishes.
    """
    if index is None:
        index = build_index((ell,))
    square = index.flags[ell]
    n, aa, bb = N % ell, a % ell, b % ell
    if aa == bb == 0:
        return bytes([1] + [0] * (ell - 1))
    if aa == 0 or bb == 0:
        return bytes([int(n == 0)] + [1] * (ell - 1))
    c = 4 * aa * bb * n % ell
    return bytes(square[(u * u - c) % ell] for u in range(ell))


@dataclass(frozen=True)
class Candidate:
    index: int
    u: int


@dataclass(frozen=True)
class WeightedSieve:
    N: int
    a: int
    b: int
    m: int
    sigma: int
    tau: int
    step: int
    index: ResidueIndex
    masks: tuple
    skipped_primes: tuple

    def accepts(self, u):
        """Whether u is in this row's progression and passes all local masks."""
        return ((u - self.tau) % self.step == 0
                and all(mask[u % ell] for ell, mask in self.masks))

    def candidates(self, i_start, i_stop):
        """Stream passing candidates; makes no claim the true index is in range."""
        if not isinstance(i_start, int) or not isinstance(i_stop, int):
            raise TypeError("index interval endpoints must be integers")
        if i_stop < i_start:
            raise ValueError("i_stop must be at least i_start")
        for i in range(i_start, i_stop):
            u = self.tau + self.step * i
            if all(mask[u % ell] for ell, mask in self.masks):
                yield Candidate(i, u)

    def recover(self, u):
        """Return sorted proper positive factors, or None; primality is not tested.

        This exact verifier may be called on any integer u, even outside the
        declared progression.  Both quadratic-root assignments are checked.
        """
        disc = u * u - 4 * self.a * self.b * self.N
        if disc < 0:
            return None
        d = isqrt(disc)
        if d * d != disc or (u + d) % 2:
            return None
        roots = ((u + d) // 2, (u - d) // 2)
        for x, y in (roots, roots[::-1]):
            if x % self.a or y % self.b:
                continue
            q, p = x // self.a, y // self.b
            if (p > 1 and q > 1 and p * q == self.N
                    and self.a * q + self.b * p == u):
                return tuple(sorted((p, q)))
        return None


def prepare(N, a, b, m=1, sigma=0, index=None):
    """Prepare a stationary progression and its fresh-prime local masks.

    Required: N>1; nonzero integer a,b; m>=1; gcd(N,m)=gcd(sigma,m)=1; and
    a*N == b*sigma**2 (mod m).  A true witness also needs p==sigma (mod m).
    For m=1 every integer is in the progression and tau=0.  sigma may be any
    integer representative; stationarity makes tau independent of its lift.

    Proof of skipped flags: writing A=a*N/sigma and B=b*sigma modulo m**2,
    stationarity gives A-B=0 (mod m), hence (A+B)**2-4*a*b*N=0 (mod m**2).
    In addition (sigma, N/sigma) explicitly witnesses every skipped local mask.
    """
    if not all(isinstance(x, int) for x in (N, a, b, m, sigma)):
        raise TypeError("N, a, b, m, sigma must be integers")
    if N <= 1 or not a or not b or m < 1:
        raise ValueError("require N>1, nonzero a,b, and m>=1")
    if gcd(sigma, m) != 1:
        raise ValueError("sigma must be coprime to m")
    if gcd(N, m) != 1:
        raise ValueError("N must be coprime to m; first extract gcd(N,m)")
    if (a * N - b * sigma * sigma) % m:
        raise ValueError("stationarity requires a*N == b*sigma**2 (mod m)")
    if index is None:
        index = build_index()
    step = m * m
    tau = 0 if m == 1 else (a * N * pow(sigma, -1, step) + b * sigma) % step
    skipped = tuple(ell for ell in index.flags if step % ell == 0)
    masks = tuple((ell, weighted_residue_mask(N, a, b, ell, index))
                  for ell in index.flags if ell not in skipped)
    return WeightedSieve(N, a, b, m, sigma, tau, step, index, masks, skipped)


def cost_record(sieve=None, i_start=0, i_stop=0, *, distinct_inputs=1,
                elapsed=None, peak_bytes=None, materialized_outputs=0):
    """Six-part cost ledger, with optional measured totals for a Q-input cohort.

    With no arguments, return generic bounds without measured parameter claims.
    L bounds all arithmetic operands (including queried u and discriminants).
    Conservative schoolbook bit costs are used; no unit-cost big integers or
    empirical exponent are assumed.  Measured totals must be supplied by caller.
    """
    if distinct_inputs < 1 or i_stop < i_start:
        raise ValueError("require Q>=1 and a valid half-open interval")
    elapsed = {} if elapsed is None else elapsed
    if sieve is None:
        L = primes = fresh = payload = resident = interval_size = None
    else:
        endpoints = (sieve.tau + sieve.step * i_start,
                     sieve.tau + sieve.step * max(i_start, i_stop - 1))
        operands = (sieve.N, sieve.a, sieve.b, sieve.m, sieve.sigma, sieve.step,
                    4 * sieve.a * sieve.b * sieve.N, *sieve.index.flags,
                    i_start, i_stop, *endpoints,
                    *(u * u - 4 * sieve.a * sieve.b * sieve.N for u in endpoints))
        L = max(1, *(abs(x).bit_length() for x in operands))
        primes, fresh = tuple(sieve.index.flags), len(sieve.masks)
        payload, resident = sieve.index.payload_bytes, sieve.index.resident_bytes
        interval_size = i_stop - i_start
    result = {
        "model": "classical bit operations; conservative schoolbook arithmetic",
        "parameters": {"L_bits": L, "I": interval_size,
                       "F_fresh_primes": fresh, "primes": primes,
                       "Q_distinct_inputs": distinct_inputs,
                       "materialized_outputs": materialized_outputs},
        "T_build": {"bound": "O(sum_{ell in primes} ell*(log ell)^2)",
                    "seconds": elapsed.get("build")},
        "T_setup": {"bound": "O(L^3 + sum_ell (L^2 + ell*(log ell)^2)) per input (conservative)",
                    "seconds": elapsed.get("setup")},
        "T_online": {"bound": "O(I*(F+1)*L^2) for this direct finite scan",
                     "seconds": elapsed.get("query")},
        "T_verify": {"bound": "O(L^2*log L) per attempted candidate (safe upper bound)",
                     "seconds": elapsed.get("verify")},
        "S_index": {"bound": "O(sum_ell ell + sum_ell log ell) bytes",
                    "payload_bytes": payload,
                    "python_resident_bytes": resident},
        "S_peak": {"bound": "O(sum_ell ell + L) bytes streaming; add O(K*L) for K outputs",
                   "python_traced_peak_bytes": peak_bytes},
        "amortization": {
            "formula": "T_build/Q + (sum_j T_setup_j + T_online_j + T_verify_j)/Q",
            "seconds_per_distinct_input": None,
        },
        "scope": "A sound row-dependent finite sieve and exact verifier, not a complete HH solver; no exponent improvement claimed.",
    }
    if all(elapsed.get(k) is not None for k in ("build", "setup", "query", "verify")):
        result["amortization"]["seconds_per_distinct_input"] = sum(elapsed[k] for k in ("build", "setup", "query", "verify")) / distinct_inputs
    return result
