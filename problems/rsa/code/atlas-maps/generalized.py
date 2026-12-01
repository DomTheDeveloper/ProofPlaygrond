"""The general method behind the atlas tooth search, and solvers on other equations.

Fermat's half-sum search is one instance of a single template:

    THE GENERAL METHOD -- a congruence of squares from a screened quadratic
    relation. Pick an integer parameter ``t`` and a quadratic
    ``R(t) = A*t**2 + B*t + C`` whose being a perfect square exposes a
    factorization of ``N``. Screen ``t`` by requiring ``R(t)`` to be a quadratic
    residue modulo small moduli -- sound because a genuine square is a QR
    everywhere -- then test only the survivors with one exact integer sqrt.

The atlas `HalfSumIndex` is the heavily optimized specialization of this
template to ``R(t) = t**2 - N`` (the half-sum), with the admissible residues
precompiled into periodic bitmasks. `screened_square_scan` below is the general
engine for any ``(A, B, C)``; it reuses the atlas `square_table` for the QR
flags and a small CRT wheel for the stride. Different ``(A, B, C)`` -- and the
form-cycle walk of SQUFOF in `squfof.py` -- are the "different equations":

    half-sum difference   R(t) = t**2 - N          (Fermat; `fermat_scan`)
    multiplier difference R(t) = t**2 - k*N         (Lehman; see strategies.lehman)
    sum of two squares    R(t) = N - t**2           (Euler; `euler_factor`)
    one-line per k        s = ceil(sqrt(k*N)), s**2 - k*N = square (Hart; `hart_olf`)
    square forms on a cycle   continued fraction of sqrt(k*N)      (SQUFOF; squfof.py)

Each turns a hit into a congruence ``x**2 = y**2 (mod N)`` and a gcd.
"""
from math import gcd, isqrt, prod

from residues import square_table
from strategies import sqrt_if_square

SCAN_MODULI = (8, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


def _allow(A, B, C, m):
    """Byte table: allow[r]==1 iff A*r*r+B*r+C is a square modulo m."""
    flags, _ = square_table(m)
    return bytes(1 if flags[(A * r * r + B * r + C) % m] else 0 for r in range(m))


def _build_screen(A, B, C, moduli):
    """Return (wheel_mod, sorted admissible residues mod wheel, [(m, allow_m) rest])."""
    tables = [(m, _allow(A, B, C, m)) for m in moduli]
    # Greedily absorb the densest small moduli into a CRT wheel (product <= cap).
    wheel_mod, wheel_res = 1, [0]
    rest = []
    for m, allow in tables:
        if wheel_mod * m <= 5000 and gcd(wheel_mod, m) == 1:
            new = [w + wheel_mod * j for w in wheel_res for j in range(m) if allow[(w + wheel_mod * j) % m]]
            wheel_mod *= m
            wheel_res = sorted(set(r % wheel_mod for r in new))
        else:
            rest.append((m, allow))
    return wheel_mod, wheel_res, rest


def screened_square_scan(A, B, C, t_lo, t_hi, *, moduli=SCAN_MODULI, max_tests=None, want="first"):
    """Yield (t, r) with A*t*t + B*t + C == r*r for t_lo <= t <= t_hi.

    ``want='first'`` stops at the first hit; ``want='all'`` yields every hit.
    ``max_tests`` caps the exact integer-sqrt tests (survivors), not the scan.
    """
    if t_hi < t_lo:
        return
    wheel_mod, wheel_res, rest = _build_screen(A, B, C, moduli)
    tests = 0
    base = t_lo - (t_lo % wheel_mod)
    while base <= t_hi:
        for w in wheel_res:
            t = base + w
            if t < t_lo:
                continue
            if t > t_hi:
                break
            ok = True
            for m, allow in rest:
                if not allow[t % m]:
                    ok = False
                    break
            if not ok:
                continue
            if max_tests is not None and tests >= max_tests:
                return
            tests += 1
            r = sqrt_if_square(A * t * t + B * t + C)
            if r is not None:
                yield t, r
                if want == "first":
                    return
        base += wheel_mod


# --- instance 1: Fermat (difference of squares), via the general scan ---------
def fermat_scan(n, max_steps=1 << 16, **kw):
    """Fermat as an instance of the general method: R(a)=a^2-N, a from ceil(sqrt N)."""
    root = isqrt(n)
    if root * root == n:
        return root
    lo = root + 1
    for a, r in screened_square_scan(1, 0, -n, lo, lo + max_steps, **kw):
        g = a - r
        if 1 < g < n:
            return g
    return None


# --- instance 2: Euler's method (sum of two squares) --------------------------
def two_square_reps(n, *, cap=None, max_reps=2):
    """Representations n = a^2 + b^2 with 0 <= a <= b, via R(a)=N-a^2 a square."""
    hi = isqrt(n // 2)
    if cap is not None:
        hi = min(hi, cap)
    reps = []
    for a, b in screened_square_scan(-1, 0, n, 0, hi, want="all"):
        reps.append((a, b))
        if len(reps) >= max_reps:
            break
    return reps


def euler_factor(n, *, cap=None):
    """Factor N from two distinct representations N = a^2+b^2 = c^2+d^2.

    Only applies when N has >= 2 essentially different two-square representations
    (e.g. a product of two primes = 1 mod 4). Returns (factor, stats).
    """
    stats = {"method": "euler", "reps_found": 0}
    if n % 2 == 0:
        return 2, stats
    if n % 4 == 3:            # no representation at all
        return None, stats
    reps = two_square_reps(n, cap=cap, max_reps=2)
    stats["reps_found"] = len(reps)
    if len(reps) < 2:
        return None, stats
    (a, b), (c, d) = reps[0], reps[1]
    # (ad - bc)(ad + bc) = N(d^2 - b^2) == 0 mod N, so a gcd splits N.
    for x in (a * d - b * c, a * d + b * c, a * c - b * d, a * c + b * d):
        g = gcd(abs(x), n)
        if 1 < g < n:
            return g, stats
    return None, stats


# Hart's one-line factorization is the multiplier-indexed sibling of this family
# (one candidate s=ceil(sqrt(kN)) per multiplier k). It lives in strategies.py
# (strategies.hart_olf) so the dispatcher ladder can use it without an import
# cycle; it is listed in the taxonomy above for completeness.
