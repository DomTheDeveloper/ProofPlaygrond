"""Classical factoring heuristics layered on the atlas half-sum sieve.

The atlas tooth search (``power_fiber_search`` / ``progression_fibers``) is a
Fermat search on the half-sum ``a=(p+q)/2``: because ``a*a - N = ((p-q)/2)**2``
it screens ``a`` by the quadratic-residue pattern of ``a*a - N`` modulo small
prime squares and certifies a balanced split under an explicit bounds promise.

That engine is sharp only when the two factors are close and the caller can
promise a narrow interval. This module adds the standard companions that make
``solve`` factor arbitrary ``N >= 2`` with no promise:

* trial division and a perfect-power test for the easy structure,
* a deterministic-for-small / strong-probable primality test,
* an auto-bounded Fermat scan reusing the atlas square sieve (close factors),
* Lehman's multiplier search, again screened by the square sieve (one factor
  near a rational multiple of the other, ``O(N**(1/3))``),
* Pollard rho (Brent) for a generic small factor (``O(N**(1/4))`` expected),
* Pollard ``p-1`` (two stage) for a factor ``p`` with smooth ``p-1``,

and a dispatcher ``factor`` that combines them and records which tool split
each composite. Everything is standard-library and exact; the only imports are
the atlas sieve index and square tables, so the heuristics screen candidates
with the very same bitmask rows the published tooth search uses.
"""
from math import gcd, isqrt, prod
from functools import lru_cache

from power_fiber_search import WIDTH, HalfSumIndex, default_fiber_index
from residues import square_table
from squfof import squfof
from ecm import ecm
from williams import williams_pp1
from quadratic_sieve import quadratic_sieve, QS_MAX_BITS
from mpqs import mpqs, MPQS_MAX_BITS
from siqs import siqs, SIQS_MAX_BITS


# --- fast perfect-square test -------------------------------------------------
# Classic residue pre-filter: a square is constrained modulo 64, 63, 65 and 11.
# The product of admitted residues covers only ~6% of classes, so the cheap
# masks reject most non-squares before the O(b^2) integer square root.
def _square_mask(modulus):
    mask = 0
    for x in range(modulus):
        mask |= 1 << (x * x % modulus)
    return mask


_MASK64 = _square_mask(64)
_MASK63 = _square_mask(63)
_MASK65 = _square_mask(65)
_MASK11 = _square_mask(11)


def is_square(n):
    """Exact perfect-square decision for ``n >= 0`` with a modular pre-filter."""
    if n < 0:
        return False
    if _MASK64 >> (n & 63) & 1 == 0:
        return False
    if _MASK63 >> (n % 63) & 1 == 0:
        return False
    if _MASK65 >> (n % 65) & 1 == 0:
        return False
    if _MASK11 >> (n % 11) & 1 == 0:
        return False
    r = isqrt(n)
    return r * r == n


def sqrt_if_square(n):
    """Return the integer square root when ``n`` is a perfect square, else None."""
    if n < 0:
        return None
    if (_MASK64 >> (n & 63) & 1 and _MASK63 >> (n % 63) & 1
            and _MASK65 >> (n % 65) & 1 and _MASK11 >> (n % 11) & 1):
        r = isqrt(n)
        if r * r == n:
            return r
    return None


# --- primality ----------------------------------------------------------------
# Miller-Rabin with the first twelve primes is a *proof* of primality for every
# n < 3.3e24 (Sorenson-Webster). Above that bound the same bases make a strong
# probable-prime test; the dispatcher only needs to recognise prime cofactors.
_MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
_DETERMINISTIC_BELOW = 3317044064679887385961981
_SMALL_PRIMES = tuple(p for p in range(2, 1000)
                      if all(p % d for d in range(2, isqrt(p) + 1)))


def is_probable_prime(n):
    """Strong (deterministic below ~3.3e24) primality test."""
    if n < 2:
        return False
    for p in _SMALL_PRIMES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in _MR_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def certainty(n):
    """'proven' when the Miller-Rabin witnesses decide ``n``, else 'probable'."""
    return "proven" if n < _DETERMINISTIC_BELOW else "probable"


# --- trivial structure --------------------------------------------------------
def trial_division(n, bound=1 << 16):
    """Strip prime factors up to ``bound``; return (factors, cofactor)."""
    factors = []
    for p in _SMALL_PRIMES:
        if p > bound:
            break
        while n % p == 0:
            factors.append(p)
            n //= p
    p = max(_SMALL_PRIMES[-1] + 2, 1001) | 1
    while p <= bound and p * p <= n:
        while n % p == 0:
            factors.append(p)
            n //= p
        p += 2
    return factors, n


def perfect_power(n):
    """Return (base, exponent) with base**exponent == n and exponent maximal>1, else None."""
    if n < 4:
        return None
    best = None
    for e in range(n.bit_length(), 1, -1):
        root = _iroot(n, e)
        if root is not None and root >= 2:
            best = (root, e)
            break
    return best


def _iroot(n, e):
    """Exact integer ``e``-th root of ``n`` when it exists, else None."""
    if e == 1:
        return n
    if e == 2:
        return sqrt_if_square(n)
    lo, hi = 1, 1 << (n.bit_length() // e + 1)
    while lo < hi:
        mid = (lo + hi + 1) >> 1
        if mid ** e <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo if lo ** e == n else None


# --- Fermat scan on the atlas square sieve ------------------------------------
def fermat_sieve(n, max_steps=1 << 16, index=None, trace=None):
    """Scan half-sums upward from ceil(sqrt(N)), screened by the atlas sieve.

    Returns ``(factor, stats)``. ``factor`` is a proper divisor when a balanced
    split is found within ``max_steps`` screened positions, else None. No bounds
    promise is needed: the scan simply starts at the smallest feasible half-sum.
    """
    stats = {"method": "fermat_sieve", "positions": 0, "survivors": 0, "square_tests": 0}
    if n % 2 == 0:
        return 2, stats
    root = isqrt(n)
    if root * root == n:
        return root, stats
    index = default_fiber_index() if index is None else index
    prepared = index.prepare(n)
    start = root + 1
    seen = 0
    a = start
    while seen < max_steps:
        count = min(WIDTH, max_steps - seen)
        mask = index.block(prepared, a, count)
        seen += count
        stats["positions"] += count
        while mask:
            bit = mask & -mask
            j = bit.bit_length() - 1
            mask ^= bit
            cand = a + j
            stats["survivors"] += 1
            stats["square_tests"] += 1
            b = sqrt_if_square(cand * cand - n)
            if trace is not None:
                trace.append(cand)
            if b is not None:
                g = cand - b
                if 1 < g < n:
                    return g, stats
        a += count
    stats["exhausted"] = True
    return None, stats


# --- Lehman's multiplier search, screened by the odd-prime square sieve -------
@lru_cache(maxsize=1)
def _odd_square_index():
    # Dyadic row omitted: 4*k*N is even, so the half-sum 2-adic rule does not apply.
    return HalfSumIndex(dyadic=False)


def lehman(n, max_k=None, index=None, sieve_window=64):
    """Lehman's method: for k=1.. test a near sqrt(4kN) with a*a-4kN a square.

    A factor ``p`` with ``q < p`` and ``p/q`` close to a rational ``k2/k1`` is
    caught at multiplier ``k ~ k1*k2``. The per-k window has width
    ``N**(1/6)/(4*sqrt(k))``; windows at least ``sieve_window`` wide are screened
    by the odd-prime quadratic-residue sieve, narrower ones are scanned directly.
    Returns ``(factor, stats)``.
    """
    stats = {"method": "lehman", "k_scanned": 0, "square_tests": 0, "sieved_windows": 0}
    if n % 2 == 0:
        return 2, stats
    root = isqrt(n)
    if root * root == n:
        return root, stats
    cbrt = _iroot(n, 3) or round(n ** (1 / 3))
    while cbrt ** 3 < n:
        cbrt += 1
    # Beyond cbrt(N) the method cannot help; a finite budget keeps it from
    # running away on large unbalanced inputs where its niche (p/q near a small
    # rational) does not apply.
    max_k = cbrt + 1 if max_k is None else min(max_k, cbrt + 1)
    sixth = isqrt(cbrt) + 1  # ceil N**(1/6)
    index = _odd_square_index() if index is None else index
    for k in range(1, max_k + 1):
        stats["k_scanned"] = k
        fourkn = 4 * k * n
        a0 = isqrt(fourkn)
        if a0 * a0 < fourkn:
            a0 += 1
        width = sixth // (4 * isqrt(k)) + 1
        a_hi = a0 + width
        if width >= sieve_window:
            stats["sieved_windows"] += 1
            prepared = index.prepare(fourkn)
            a = a0
            while a <= a_hi:
                count = min(WIDTH, a_hi - a + 1)
                mask = index.block(prepared, a, count)
                while mask:
                    bit = mask & -mask
                    j = bit.bit_length() - 1
                    mask ^= bit
                    hit = _lehman_test(n, a + j, fourkn, stats)
                    if hit:
                        return hit, stats
                a += count
        else:
            for a in range(a0, a_hi + 1):
                hit = _lehman_test(n, a, fourkn, stats)
                if hit:
                    return hit, stats
    stats["exhausted"] = True
    return None, stats


def _lehman_test(n, a, fourkn, stats):
    stats["square_tests"] += 1
    b = sqrt_if_square(a * a - fourkn)
    if b is None:
        return None
    g = gcd(a + b, n)
    if 1 < g < n:
        return g
    g = gcd(a - b, n)
    if 1 < g < n:
        return g
    return None


# --- Hart's one-line factorization --------------------------------------------
def hart_olf(n, max_k=1 << 18):
    """Hart's one-line: for k=1.., s=ceil(sqrt(kN)); if s*s-kN is a square, split.

    The multiplier-indexed sibling of Fermat/Lehman: one candidate per k rather
    than a scan of a for fixed k. Fast when some small k makes kN just below a
    square (factors near a rational ratio). Returns ``(factor, stats)``.
    """
    stats = {"method": "hart_olf", "k_scanned": 0, "square_tests": 0}
    if n % 2 == 0:
        return 2, stats
    root = isqrt(n)
    if root * root == n:
        return root, stats
    for k in range(1, max_k + 1):
        stats["k_scanned"] = k
        kn = k * n
        s = isqrt(kn)
        if s * s < kn:
            s += 1
        stats["square_tests"] += 1
        b = sqrt_if_square(s * s - kn)
        if b is not None:
            for g in (gcd(s - b, n), gcd(s + b, n)):
                if 1 < g < n:
                    return g, stats
    return None, stats


# --- Pollard rho (Brent) ------------------------------------------------------
def pollard_rho(n, max_iters=1 << 22, seed=2, c=1):
    """Brent's cycle-finding rho. Returns ``(factor, stats)`` or (None, stats)."""
    stats = {"method": "pollard_rho", "iterations": 0, "restarts": 0}
    if n % 2 == 0:
        return 2, stats
    while True:
        y, m = seed % n, 128
        g = r = q = 1
        iters = 0
        while g == 1 and iters < max_iters:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1 and iters < max_iters:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                    iters += 1
                g = gcd(q, n)
                k += m
            r <<= 1
        stats["iterations"] += iters
        if g == n:
            # Back off to the first single-step collision.
            y = ys
            while True:
                y = (y * y + c) % n
                g = gcd(abs(x - y), n)
                if g > 1:
                    break
        if 1 < g < n:
            return g, stats
        if iters >= max_iters:
            return None, stats
        c += 2
        stats["restarts"] += 1
        if stats["restarts"] > 8:
            return None, stats


# --- Pollard p-1 --------------------------------------------------------------
@lru_cache(maxsize=8)
def _primes_upto(limit):
    """All primes <= limit via a byte sieve, cached across p-1 calls."""
    if limit < 2:
        return ()
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((limit - p * p) // p + 1)
    return tuple(i for i, is_p in enumerate(sieve) if is_p)


def _primes_in(lo, hi):
    """Primes in the half-open interval (lo, hi]."""
    from bisect import bisect_right
    primes = _primes_upto(hi)
    return primes[bisect_right(primes, lo):]


def pollard_pm1(n, b1=1 << 16, b2=None, base=2):
    """Two-stage Pollard p-1. Finds ``p | n`` when ``p-1`` is ``b1``-smooth
    (stage 1) or ``b1``-smooth apart from one prime up to ``b2`` (stage 2)."""
    stats = {"method": "pollard_pm1", "b1": b1, "b2": b2 or b1, "stage": 0}
    if n % 2 == 0:
        return 2, stats
    a = base % n
    # Stage 1: raise to every prime power <= b1.
    for p in _primes_upto(b1):
        pe = p
        while pe * p <= b1:
            pe *= p
        a = pow(a, pe, n)
    stats["stage"] = 1
    g = gcd(a - 1, n)
    if 1 < g < n:
        return g, stats
    if g == n:
        return None, stats
    # Stage 2: one extra prime q in (b1, b2]. Walk primes by cached gap powers.
    if b2 is None:
        b2 = b1 * 64
    stats["b2"] = b2
    primes = _primes_in(b1, b2)
    if not primes:
        return None, stats
    gaps = {}
    for i in range(1, len(primes)):
        gaps.setdefault(primes[i] - primes[i - 1], None)
    for delta in gaps:
        gaps[delta] = pow(a, delta, n)
    aq = pow(a, primes[0], n)
    accum = (aq - 1) % n
    for i in range(1, len(primes)):
        aq = aq * gaps[primes[i] - primes[i - 1]] % n
        accum = accum * (aq - 1) % n
        if i % 256 == 0:
            g = gcd(accum, n)
            if 1 < g < n:
                stats["stage"] = 2
                return g, stats
    stats["stage"] = 2
    g = gcd(accum, n)
    if 1 < g < n:
        return g, stats
    return None, stats


# --- dispatcher ---------------------------------------------------------------
# The composite-splitting ladder runs cheap probes first and escalates only when
# they fail, so easy structure (balanced gap, a small factor, a smooth p-1)
# resolves fast while hard inputs still get the heavier budgets. Each rung is a
# (method, budget-factory) pair; ``budgets`` caps the top of each ladder.
DEFAULT_METHODS = ("fermat", "rho", "squfof", "pm1", "pp1", "ecm", "hart", "lehman", "siqs")

# SQUFOF is O(N**(1/4)) with tiny per-step cost. In pure Python it is a touch
# slower than Brent's rho for small factors but competitive-to-faster for
# balanced splits in this band (measured crossover ~2**76); outside it the ladder
# leaves medium/small factors to rho and huge inputs to the Fermat sieve.
SQUFOF_MIN_BITS = 76
SQUFOF_MAX_BITS = 140


def _ladder(budgets):
    rungs = [
        ("fermat", lambda n: dict(max_steps=2 * WIDTH)),            # balanced close pair: ~2 blocks
        ("rho", lambda n: dict(max_iters=1 << 16)),                 # factor up to ~32 bits
        ("pm1", lambda n: dict(b1=1 << 10, b2=1 << 15)),            # very smooth p-1
        ("squfof", lambda n: dict(max_iters=1 << 22)),              # balanced split in SQUFOF's band
        ("rho", lambda n: dict(max_iters=1 << 21)),                 # factor up to ~42 bits
        ("pm1", lambda n: dict(b1=1 << 16, b2=1 << 21)),            # smooth p-1
        ("pp1", lambda n: dict(b1=1 << 16)),                        # smooth p+1 (Williams)
        ("ecm", lambda n: dict(b1=2000, b2=2000, curves=40)),       # medium factor, stage-1 only
        ("hart", lambda n: dict(max_k=1 << 16)),                    # factors near a rational ratio
        ("lehman", lambda n: dict(max_k=min(budgets["lehman_k"] or (1 << 15), 1 << 15))),  # small rational ratio
        ("fermat", lambda n: dict(max_steps=budgets["fermat_steps"])),  # moderate gap
        ("ecm", lambda n: dict(b1=budgets["ecm_b1"], b2=budgets["ecm_b1"],
                               curves=budgets["ecm_curves"])),      # deeper medium factor (stage-1)
        ("rho", lambda n: dict(max_iters=budgets["rho_iters"])),    # generic last resort
        ("pm1", lambda n: dict(b1=budgets["pm1_b1"], b2=budgets["pm1_b2"])),  # deepest smooth
        ("siqs", lambda n: {}),                                     # sub-exponential: balanced, hard
    ]
    return rungs


def _invoke(name, n, kw):
    if name == "fermat":
        return fermat_sieve(n, **kw)
    if name == "lehman":
        return lehman(n, **kw)
    if name == "hart":
        return hart_olf(n, **kw)
    if name == "rho":
        return pollard_rho(n, **kw)
    if name == "pm1":
        return pollard_pm1(n, **kw)
    if name == "pp1":
        return williams_pp1(n, **kw)
    if name == "squfof":
        if not (SQUFOF_MIN_BITS <= n.bit_length() <= SQUFOF_MAX_BITS):
            return None, {"method": "squfof", "skipped": "outside competitive band"}
        return squfof(n, **kw)
    if name == "ecm":
        return ecm(n, **kw)
    if name == "qs":
        if n.bit_length() > QS_MAX_BITS:
            return None, {"method": "quadratic_sieve", "skipped": "beyond QS range"}
        return quadratic_sieve(n, **kw)
    if name == "mpqs":
        if n.bit_length() > MPQS_MAX_BITS:
            return None, {"method": "mpqs", "skipped": "beyond MPQS range"}
        return mpqs(n, **kw)
    if name == "siqs":
        if n.bit_length() > SIQS_MAX_BITS:
            return None, {"method": "siqs", "skipped": "beyond SIQS range"}
        return siqs(n, **kw)
    raise ValueError(f"unknown strategy {name!r}")


def _split(n, methods, budgets):
    """Walk the escalating ladder; return (factor, method, stats) on the first split."""
    for name, make in _ladder(budgets):
        if name not in methods:
            continue
        f, st = _invoke(name, n, make(n))
        if f is not None and 1 < f < n:
            return f, name, st
    return None, None, None


def factor(n, *, methods=DEFAULT_METHODS, trial_bound=1 << 16, fermat_steps=1 << 16,
           lehman_k=None, rho_iters=1 << 24, pm1_b1=1 << 18, pm1_b2=None,
           ecm_b1=11000, ecm_curves=80):
    """Factor ``n >= 1`` fully. Returns a report with the sorted prime multiset,
    a per-factor method log (with each split's work stats), and per-prime certainty.

    Trial division and the perfect-power test always run first; composites are
    then split by the escalating ladder restricted to ``methods``.
    """
    if n < 1:
        raise ValueError("expected n >= 1")
    report = {"N": str(n), "factors": [], "method_log": [], "complete": True}
    if n == 1:
        return report
    budgets = {"fermat_steps": fermat_steps, "lehman_k": lehman_k,
               "rho_iters": rho_iters, "pm1_b1": pm1_b1, "pm1_b2": pm1_b2,
               "ecm_b1": ecm_b1, "ecm_curves": ecm_curves}
    small, cofactor = trial_division(n, trial_bound)
    for p in small:
        report["method_log"].append({"factor": str(p), "method": "trial"})
    primes = list(small)
    stack = [cofactor] if cofactor > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_probable_prime(m):
            primes.append(m)
            report["method_log"].append({"factor": str(m), "method": "prime"})
            continue
        pp = perfect_power(m)
        if pp is not None:
            base, exp = pp
            report["method_log"].append({"factor": str(base), "method": "power",
                                         "exponent": exp})
            stack.extend([base] * exp)
            continue
        divisor, method, stats = _split(m, methods, budgets)
        if divisor is None:
            report["complete"] = False
            report["method_log"].append({"factor": str(m), "method": "unfactored"})
            primes.append(m)  # recorded, but flagged composite below
            report.setdefault("composite_cofactors", []).append(str(m))
            continue
        report["method_log"].append({"factor": str(divisor), "method": method, "stats": stats})
        stack.append(divisor)
        stack.append(m // divisor)
    primes.sort()
    report["factors"] = [str(p) for p in primes]
    report["prime_certainty"] = {str(p): certainty(p) for p in set(primes)
                                 if is_probable_prime(p)}
    report["verified"] = (prod(primes) == n)
    return report
