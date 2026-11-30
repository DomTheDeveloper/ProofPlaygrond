"""Sawtooth binary search for N = p*q with distinct primes p > q.

A tooth is labelled by its larger prime p. Search its numerical row interval
without enumerating prime rows. For a cut r above sqrt(N), p > r exactly when
q <= (N-1)//r. The built-in comparator certifies each direction from N alone.

getPairs(N, trace=callback) sends (row, "HIGHER"/"LOWER"/"FOUND") to callback.
By default a cut can fall between prime teeth. prime_cuts=True selects actual
prime teeth for every comparison without counting their ranks.
max_work counts cofactor candidates in GCD batches and half-sums tested for a
square across all cuts. None is unlimited. A 2048-bit input can exhaust this
budget. Returned factors multiply exactly to N. Their primality is checked by
SymPy's isprime, a probable-prime test for integers above 64 bits.
Requires SymPy. Run this file with --help for the command-line interface.
"""

from bisect import bisect_left, bisect_right
from functools import lru_cache
from itertools import islice
from math import gcd, isqrt, prod
from operator import index

from sympy import isprime, nextprime, prevprime, primepi, primerange, sieve


DEFAULT_MAX_WORK = 250_000
_INVALID = "Expected a product of two distinct primes in the supplied tooth interval"
_PAGE = 32_768
_SUM_MOD = 64 * 3 * 5 * 7
_LOCAL_MODULI = (64, 3, 5, 7)
_LOCAL_SQUARES = {m: frozenset(x*x % m for x in range(m // 2 + 1)) for m in _LOCAL_MODULI}
_REPEATS = {m: ((1 << _SUM_MOD) - 1) // ((1 << m) - 1) for m in _LOCAL_MODULI}


class SearchLimitExceeded(RuntimeError):
    """The work limit was reached before an exact decision was available."""


def prime_rows(low, high):
    """Yield primes in the inclusive interval [low, high]."""
    return primerange(low, high + 1)


def tooth_domain(N, *, count_rows=None):
    """Return (first row bound, upper bound, prime count or None).

    Small inputs retain the original exact row/count metadata. Large inputs
    default to implicit integer bounds. Set count_rows=True to explicitly
    request exact prime ranks (potentially very expensive), or False to skip.
    """
    n = index(N)
    high = n // 3
    if high < 3:
        return 0, high, 0
    root = isqrt(n)
    if root >= high:
        return 0, high, 0
    if count_rows is False or (count_rows is None and high > 1_000_000):
        return root + 1, high, None
    first = int(nextprime(root))
    if int(prevprime(first)) * first < n:
        first = int(nextprime(first))
    if first > high:
        return 0, high, 0
    return first, high, int(primepi(high) - primepi(first - 1))


def middle_row(low, high, offset):
    """Return a prime by zero-based rank, for callers requesting an exact rank."""
    if offset >= 0:
        row = next(islice(prime_rows(low, high), offset, offset + 1), None)
        if row is not None:
            return row
    raise ValueError("Empty tooth interval")


def _ceil_div(n, d):
    return -(-n // d)


def _odd_floor(n):
    return n if n % 2 else n - 1


def _direction(p, row):
    if p == row:
        return "FOUND"
    return "HIGHER" if p > row else "LOWER"


def _checked_pair(n, p):
    q, rem = divmod(n, p)
    if rem or not 1 < q < p or not isprime(q) or not isprime(p):
        raise ValueError(_INVALID)
    return p, q


def hilo_slow(N, row_prime):
    """Reference comparator for a promised semiprime, using prime trial division."""
    n, row = index(N), index(row_prime)
    if row <= isqrt(n):
        return "HIGHER"
    if n % row == 0 and 1 < n // row < row:
        return "FOUND"
    cutoff = (n - 1) // row
    return "HIGHER" if any(n % d == 0 for d in prime_rows(2, cutoff)) else "LOWER"


@lru_cache(maxsize=sum(_LOCAL_MODULI))
def _wheel_column(m, r):
    squares = _LOCAL_SQUARES[m]
    base = sum(1 << x for x in range(m) if (x*x - r) % m in squares)
    return base * _REPEATS[m]


def _half_sum_wheel(n_mod):
    # The four moduli are coprime, so local square roots combine by CRT.
    mask = _wheel_column(64, n_mod % 64)
    for m in _LOCAL_MODULI[1:]:
        mask &= _wheel_column(m, n_mod % m)
    return mask


_ORDER_AFTER = 16
_ROW_PROBES = 16


def _cold_offsets(mask, phase):
    base = phase
    bits = mask >> phase
    next_base = _SUM_MOD
    for _ in range(_ROW_PROBES):
        if not bits:
            base = next_base
            next_base += _SUM_MOD
            bits = mask
        bit = bits & -bits
        yield base + bit.bit_length() - 1
        bits ^= bit


class _WheelRow:
    """Start with a bit mask. A frequently probed row gets a sorted offset array."""
    __slots__ = ('mask', 'visits', 'ordered')

    def __init__(self, mask):
        self.mask = mask
        self.visits = 0
        self.ordered = None

    def offsets(self, phase):
        if self.ordered is None:
            self.visits += 1
            if self.visits < _ORDER_AFTER:
                return _cold_offsets(self.mask, phase)
            row = []
            for i, byte in enumerate(self.mask.to_bytes((_SUM_MOD + 7) // 8, 'little')):
                while byte:
                    bit = byte & -byte
                    row.append(8*i + bit.bit_length() - 1)
                    byte ^= bit
            # Pad by a whole probe, even when a row has fewer than 16 positions.
            count = len(row)
            tail = [row[j % count] + _SUM_MOD * (1 + j // count) for j in range(_ROW_PROBES)]
            self.ordered = tuple(row + tail)
        pos = bisect_left(self.ordered, phase, 0, len(self.ordered) - _ROW_PROBES)
        return self.ordered[pos:pos + _ROW_PROBES]


@lru_cache(maxsize=32)
def _wheel_row(n_mod):
    return _WheelRow(_half_sum_wheel(n_mod))


@lru_cache(maxsize=4)
def _prime_page(page):
    """Odd primes in one fixed-size segment. Only base primes up to its root are needed."""
    first = page * _PAGE + 1
    last = first + _PAGE - 2
    flags = bytearray([1]) * (_PAGE // 2)
    if first == 1:
        flags[0] = 0
    for p in sieve.primerange(3, isqrt(last) + 1):
        multiple = max(p * p, _ceil_div(first, p) * p)
        if multiple % 2 == 0:
            multiple += p
        pos = (multiple - first) // 2
        if pos < len(flags):
            flags[pos::p] = bytes(1 + (len(flags) - 1 - pos) // p)
    return tuple(first + 2 * i for i, keep in enumerate(flags) if keep)


class _RowOracle:
    """Incrementally certify cuts using a small-q prefix and a low-row prefix."""

    def __init__(self, n, max_work):
        self.n = n
        self.remaining = None if max_work is None else index(max_work)
        if self.remaining is not None and self.remaining < 0:
            raise ValueError("max_work must be nonnegative or None")
        self.q_min = 3
        self.q_max = isqrt(n)
        self.a_min = 0
        self.witness = None

    def _take(self, requested):
        if self.remaining is None:
            return requested
        if self.remaining == 0:
            raise SearchLimitExceeded("Candidate budget exhausted with the factorization unresolved")
        used = min(requested, self.remaining)
        self.remaining -= used
        return used

    def _cofactor_block(self, cutoff):
        """Candidates and the last odd integer covered by this block."""
        start = self.q_min
        size = max(4, min(256, 8192 // start.bit_length()))
        if cutoff - start >= 2 * size and start < 2**32:
            # The segment sieve never needs base primes above 65,536.
            page = start // _PAGE
            end = min(cutoff, (page + 1) * _PAGE - 1)
            primes = _prime_page(page)
            i, j = bisect_left(primes, start), bisect_right(primes, end)
            if i == j:
                return (), end
            k = i + self._take(min(size, j - i))
            return primes[i:k], end if k == j else primes[k] - 2
        size = self._take(min(size, (cutoff - start) // 2 + 1))
        end = start + 2 * (size - 1)
        return range(start, end + 1, 2), end

    def _probe_low_rows(self, a_start, a_stop, row):
        # a(p) = (p + N/p)/2 is increasing for p > sqrt(N).
        # p <= row iff its integer half-sum is at most a_stop.
        n = self.n
        a_start = max(self.a_min, a_start)
        wheel = _wheel_row(n % _SUM_MOD)
        if not wheel.mask:
            return "HIGHER"
        phase = a_start % _SUM_MOD
        base = a_start - phase
        for offset in wheel.offsets(phase):
            a = base + offset
            self.a_min = a
            if a > a_stop:
                return "HIGHER"
            self._take(1)
            delta = a * a - n
            b = isqrt(delta)
            if b * b == delta:
                self.witness = a + b
                return _direction(self.witness, row)
            self.a_min = a + 1
        return None

    def compare(self, low, row):
        n = self.n
        quotient, remainder = divmod(n, row)
        if remainder == 0 and 1 < quotient < row:
            self.witness = row
            return "FOUND"

        # For a promised semiprime, the first possible shared divisor is q.
        # Given q >= start, a positive GCD test on [start, stop] proves q <= stop.
        # Any integer sharing a factor with N is at least q. Conversely, q
        # itself is in the prefix whenever q <= stop. Only the GCD decision is used.
        strict_bound = quotient if remainder else quotient - 1
        cutoff = _odd_floor(strict_bound)
        if cutoff < self.q_min:
            return "LOWER"
        if cutoff >= self.q_max:
            return "HIGHER"
        a_start = (low + _ceil_div(n, low) + 1) // 2
        a_stop = (row + quotient) // 2
        while self.q_min <= cutoff:
            candidates, end = self._cofactor_block(cutoff)
            if candidates and gcd(n, prod(candidates)) > 1:
                self.q_max = min(self.q_max, candidates[-1])
                return "HIGHER"
            self.q_min = end + 2
            if self.q_min <= cutoff:
                decision = self._probe_low_rows(a_start, a_stop, row)
                if decision is not None:
                    return decision
        return "LOWER"


def hilo_fast(N, row_prime, *, max_work=DEFAULT_MAX_WORK):
    """Return an exact direction for a promised semiprime, or raise SearchLimitExceeded.

    A numeric cut can lie between prime teeth. No primality test on the cut
    is required. A persistent oracle shares certified intervals inside getPairs.
    """
    n, row = index(N), index(row_prime)
    oracle = _RowOracle(n, max_work)
    if n % 2 == 0:
        return _direction(n // 2, row)
    if row <= oracle.q_max:
        return "HIGHER"
    return oracle.compare(oracle.q_max + 1, row)


hilo = hilo_fast


def sawtooth_search(N, low, high, count=None, *, max_work=DEFAULT_MAX_WORK,
                    trace=None, prime_cuts=False):
    """Bisect possible larger-factor rows in [low, high], including both bounds.

    A positive legacy prime count is accepted. The search needs only the bounds.
    Rebinding the module's hilo hook selects a custom two-argument comparator
    that receives actual prime rows. The candidate budget applies to the
    built-in comparator.
    """
    n, low, high = index(N), index(low), index(high)
    if n < 6 or count == 0 or low > high:
        raise ValueError(_INVALID)
    oracle = _RowOracle(n, max_work)
    root = oracle.q_max

    def found(row):
        result = _checked_pair(n, row)
        if trace is not None:
            trace(row, "FOUND")
        return result

    if n % 2 == 0:
        if low <= n // 2 <= high:
            return found(n // 2)
        raise ValueError(_INVALID)
    if root * root == n or isprime(n):
        raise ValueError(_INVALID)

    low, high = max(low, root + 1), min(high, n // 3)
    comparator = hilo
    while low <= high:
        # Remove gaps where no odd q can satisfy p*q = n.
        oracle.q_min = max(oracle.q_min, _ceil_div(n, high) | 1)
        oracle.q_max = min(oracle.q_max, _odd_floor(n // low))
        if oracle.q_min > oracle.q_max:
            break
        low = max(low, _ceil_div(n, oracle.q_max))
        high = min(high, n // oracle.q_min)
        if oracle.a_min:
            # Every smaller admissible half-sum has already been excluded.
            a = oracle.a_min
            low = max(low, a + isqrt(a * a - n - 1) + 1)
        low |= 1
        high = _odd_floor(high)
        if low > high:
            break
        if low == high:
            return found(low)

        row = _odd_floor((low + high) // 2)
        if prime_cuts or comparator is not hilo_fast:
            row = int(prevprime(row + 1))
            if row < low:
                row = int(nextprime(low - 1))
            if row > high:
                break
        if comparator is hilo_fast:
            direction = oracle.compare(low, row)
        else:
            direction = comparator(n, row)

        if direction == "FOUND":
            return found(row)
        if direction not in ("HIGHER", "LOWER"):
            raise ValueError("hilo must return HIGHER, LOWER, or FOUND")
        if trace is not None:
            trace(row, direction)
        if oracle.witness is not None:
            return found(oracle.witness)
        if direction == "HIGHER":
            low = row + 2
        else:
            high = row - 2
    raise ValueError(_INVALID)


def getPairs(N, *, max_work=DEFAULT_MAX_WORK, trace=None, prime_cuts=False):
    """Return (larger prime, smaller prime) for a product of two distinct primes."""
    n = index(N)
    return sawtooth_search(n, 2, n // 2, max_work=max_work, trace=trace,
                           prime_cuts=prime_cuts)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("N", nargs="?", default=35611, type=lambda s: int(s, 0),
                        help="decimal or 0x-prefixed integer (default: 35611)")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--max-work", type=int, default=DEFAULT_MAX_WORK, metavar="TESTS",
                       help="candidate tests across all cuts (default: %(default)s)")
    group.add_argument("--unlimited", action="store_true", help="remove the candidate limit")
    parser.add_argument("--trace", action="store_true", help="print each sawtooth row and direction")
    parser.add_argument("--prime-cuts", action="store_true", help="place every cut on a prime tooth")
    args = parser.parse_args()
    try:
        pair = getPairs(args.N, max_work=None if args.unlimited else args.max_work,
                        trace=print if args.trace else None, prime_cuts=args.prime_cuts)
    except SearchLimitExceeded as exc:
        parser.exit(1, f"{exc}. Increase --max-work to search further.\n")
    except ValueError as exc:
        parser.exit(2, f"{exc}\n")
    print(pair)
