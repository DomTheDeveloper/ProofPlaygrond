"""The conditional lattice recovery stage for rounded factor hints.

The rounded-hint paper proves that a *sufficiently accurate* reading localizes
the larger factor to a short interval, and notes that Coppersmith's method then
recovers the factor in polynomial time -- but states "No lattice recovery stage
is implemented here." This module implements it: given N and an interval (or a
rounded hint plus a certified error) that pins the larger factor p to within
about N**(1/4), a Coppersmith / Howgrave-Graham lattice recovers p exactly, even
when the interval still contains exponentially many integers.

What this does NOT do, and provably cannot: obtain the hint from N alone. A hint
such as floor(sqrt(p*p - q*q)) is a function of the secret factors; computing it
from N is equivalent to factoring. The lattice only *consumes* a reading; it does
not create one. The companion `hint_feasibility` makes the threshold explicit,
and the repository's harmonic-lattice experiment already shows that readings
derived from N alone recover no independent products. Pure standard library.
"""
from __future__ import annotations
from fractions import Fraction
from math import gcd, isqrt

from rounded_hints import rounded_hint_interval, floor_root


# --------------------------------------------------------------------------- #
# LLL (exact, rational Gram-Schmidt). Correct for the modest dimensions here.
# --------------------------------------------------------------------------- #
def lll(basis, delta=Fraction(99, 100)):
    """Exact rational LLL with incremental Gram-Schmidt updates (Cohen 2.6.3)."""
    B = [[int(x) for x in row] for row in basis]
    n = len(B)
    if n == 0:
        return []

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    mu = [[Fraction(0)] * n for _ in range(n)]
    norm = [Fraction(0)] * n
    Bs = [None] * n
    # one full Gram-Schmidt up front
    for i in range(n):
        Bs[i] = [Fraction(x) for x in B[i]]
        for j in range(i):
            mu[i][j] = (sum(Fraction(B[i][c]) * Bs[j][c] for c in range(n)) / norm[j]
                        if norm[j] else Fraction(0))
            Bs[i] = [a - mu[i][j] * b for a, b in zip(Bs[i], Bs[j])]
        norm[i] = sum(c * c for c in Bs[i])

    def reduce(k, l):
        if abs(mu[k][l]) <= Fraction(1, 2):
            return
        q = _nint(mu[k][l])
        B[k] = [a - q * b for a, b in zip(B[k], B[l])]
        mu[k][l] -= q
        for j in range(l):
            mu[k][j] -= q * mu[l][j]

    k = 1
    while k < n:
        reduce(k, k - 1)
        if norm[k] >= (delta - mu[k][k - 1] ** 2) * norm[k - 1]:
            for l in range(k - 2, -1, -1):
                reduce(k, l)
            k += 1
        else:
            m = mu[k][k - 1]
            nb = norm[k] + m * m * norm[k - 1]
            mu[k][k - 1] = m * norm[k - 1] / nb if nb else Fraction(0)
            norm[k] = norm[k - 1] * norm[k] / nb if nb else Fraction(0)
            norm[k - 1] = nb
            B[k], B[k - 1] = B[k - 1], B[k]
            for j in range(k - 1):
                mu[k][j], mu[k - 1][j] = mu[k - 1][j], mu[k][j]
            for i in range(k + 1, n):
                t = mu[i][k]
                mu[i][k] = mu[i][k - 1] - m * t
                mu[i][k - 1] = t + mu[k][k - 1] * mu[i][k]
            k = max(k - 1, 1)
    return [[int(x) for x in row] for row in B]


def _nint(x):
    """Nearest integer to a Fraction (ties to nearest even is fine here)."""
    fl = x.numerator // x.denominator
    frac = x - fl
    if frac > Fraction(1, 2) or (frac == Fraction(1, 2)):
        return fl + 1
    return fl


# --------------------------------------------------------------------------- #
# Polynomial helpers over Q (lists of coefficients, index = power of x).
# --------------------------------------------------------------------------- #
def _poly_trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def _poly_gcd(a, b):
    a = [Fraction(c) for c in a]
    b = [Fraction(c) for c in b]
    _poly_trim(a)
    _poly_trim(b)
    while len(b) > 1 or b[0] != 0:
        # a mod b
        a = _poly_mod(a, b)
        a, b = b, a
    return _poly_trim(a)


def _poly_mod(a, b):
    a = [Fraction(c) for c in a]
    b = [Fraction(c) for c in b]
    _poly_trim(a)
    _poly_trim(b)
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        coef = a[-1] / b[-1]
        shift = len(a) - len(b)
        for i, bc in enumerate(b):
            a[i + shift] -= coef * bc
        _poly_trim(a)
        if len(a) == 1:
            break
    return _poly_trim(a)


# --------------------------------------------------------------------------- #
# Coppersmith / Howgrave-Graham: recover p | N given p0 with |p - p0| <= X.
# --------------------------------------------------------------------------- #
def feasible_bound(N):
    """The ~N**(1/4) additive accuracy the lattice stage needs on the factor."""
    return floor_root(isqrt(N), 2)  # floor(N**(1/4))


def recover_factor_near(N, p0, X, *, m=4, t=None):
    """Return a prime factor p of N with |p - p0| <= X, or None.

    Implements Howgrave-Graham for the monic f(x) = x + p0 and the unknown
    divisor p >= N**(1/2). Succeeds when X is below ~N**(1/4) (take m larger to
    approach the bound). The interval may contain exponentially many integers;
    the lattice still finds the one that reveals p, in polynomial time.
    """
    if N < 4 or X < 1:
        return None
    g0 = gcd(p0, N)
    if 1 < g0 < N:
        return g0
    if t is None:
        t = m  # near-optimal for beta = 1/2, degree 1
    dim = m + 1 + t
    # Polynomials with a common root x0 = p - p0 modulo p**m:
    #   g_i(x) = N**(m-i) * (x + p0)**i        for i = 0..m
    #   h_j(x) = x**j * (x + p0)**m            for j = 1..t
    f = [p0, 1]  # x + p0
    polys = []
    for i in range(m + 1):
        polys.append(_scalar_mul(_poly_pow(f, i), N ** (m - i)))
    fm = _poly_pow(f, m)
    for j in range(1, t + 1):
        polys.append([0] * j + list(fm))
    # Lattice rows: coefficient of x**l scaled by X**l.
    rows = []
    for p in polys:
        row = [0] * dim
        for l, c in enumerate(p):
            row[l] = c * (X ** l)
        rows.append(row)
    reduced = lll(rows)
    # Turn the two shortest vectors back into polynomials in x (divide col l by X**l).
    cands = sorted(reduced, key=lambda r: sum(v * v for v in r))[:3]
    polys_back = []
    for r in cands:
        coeffs = []
        ok = True
        for l, v in enumerate(r):
            xl = X ** l
            if v % xl != 0:
                ok = False
                break
            coeffs.append(v // xl)
        if ok:
            polys_back.append(_poly_trim([Fraction(c) for c in coeffs]))
    root = _integer_root(polys_back, X)
    if root is None:
        return None
    cand = p0 + root
    g = gcd(abs(cand), N)
    if 1 < g < N:
        return g
    return None


def _integer_root(polys, X):
    """Find an integer root x0 with |x0| <= X common to the reduced polynomials.

    The reduced short vectors all vanish at x0 (Howgrave-Graham), so x0 is a root
    of their polynomial gcd. The gcd need not be linear, so we read a linear gcd
    directly and otherwise isolate the integer roots of a candidate polynomial.
    """
    tries = []
    if len(polys) >= 2:
        g = polys[0]
        for h in polys[1:]:
            g = _poly_gcd(g, h)
            if len(g) <= 1:
                break
        if len(g) >= 2:
            tries.append(g)
    tries.extend(polys)
    for poly in tries:
        poly = _poly_trim([Fraction(c) for c in poly])
        if len(poly) < 2:
            continue
        if len(poly) == 2 and poly[1] != 0:         # linear: read x0 exactly
            x0 = -poly[0] / poly[1]
            if x0.denominator == 1 and abs(x0) <= X:
                return int(x0)
        root = _int_roots_of(poly, X)
        if root is not None:
            return root
    return None


def _int_roots_of(poly, X):
    """Integer root of a rational polynomial with |root| <= X, exactly verified."""
    # clear denominators -> integer coefficients, then strip the content
    denom = 1
    for c in poly:
        denom = denom * c.denominator // _igcd(denom, c.denominator)
    ic = [int(c * denom) for c in poly]
    content = 0
    for c in ic:
        content = _igcd(content, abs(c))
    if content:
        ic = [c // content for c in ic]
    # approximate real roots (coefficients fit float for the sizes the lattice
    # handles); round to integers and verify exactly against the integer poly.
    try:
        import numpy as np
        hi = max(abs(c) for c in ic)
        if hi == 0 or hi > (1 << 1000):
            return None
        rts = np.roots(list(reversed([float(c) for c in ic])))
    except Exception:
        return None
    seen = set()
    for r in rts:
        if abs(r.imag) > 1e-6:
            continue
        for cand in {int(round(r.real)), int(r.real), int(r.real) + 1, int(r.real) - 1}:
            if cand in seen or abs(cand) > X:
                continue
            seen.add(cand)
            if sum(c * cand ** i for i, c in enumerate(ic)) == 0:
                return cand
    return None


def _igcd(a, b):
    while b:
        a, b = b, a % b
    return a


def _poly_pow(p, e):
    r = [1]
    for _ in range(e):
        r = _poly_mul(r, p)
    return r


def _poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def _scalar_mul(p, s):
    return [c * s for c in p]


# --------------------------------------------------------------------------- #
# Interfaces that connect the decoder's interval to the lattice finisher.
# --------------------------------------------------------------------------- #
def recover_from_interval(N, lo, hi, *, m=4, t=None):
    """Recover a factor known to lie in [lo, hi] (inclusive) via the lattice."""
    if hi < lo:
        return None
    # Exact small intervals: just divide-test the endpoints cheaply.
    if hi - lo <= 1 << 16:
        for p in range(max(lo, 2), hi + 1):
            if N % p == 0 and 1 < p < N:
                return p
    p0 = (lo + hi) // 2
    X = (hi - lo) // 2 + 1
    return recover_factor_near(N, p0, X, m=m, t=t)


def recover_from_rounded_hint(N, estimate, error=0, *, alpha=1, beta=-1, degree=2,
                              m=4, t=None):
    """Full stage: rounded hint (with certified error) -> interval -> lattice.

    Returns a dict describing the interval, whether the lattice was feasible, and
    the recovered pair if any. The hint must be supplied; it is not derived here.
    """
    lo, hi = rounded_hint_interval(N, estimate, error, alpha=alpha, beta=beta, degree=degree)
    out = {"interval": (lo, hi), "interval_empty": lo > hi,
           "interval_width": (hi - lo + 1) if hi >= lo else 0,
           "feasible_bound": feasible_bound(N), "factor": None, "pair": None,
           "lattice_feasible": None}
    if lo > hi:
        return out
    width = hi - lo + 1
    out["lattice_feasible"] = width <= 4 * out["feasible_bound"]
    p = recover_from_interval(N, lo, hi, m=m, t=t)
    if p is not None:
        out["factor"] = p
        out["pair"] = (p, N // p) if p >= N // p else (N // p, p)
    elif not out["lattice_feasible"]:
        out["reason"] = ("interval wider than ~N**(1/4); a more accurate reading "
                         "is required (this is not obtainable from N alone)")
    return out


def hint_feasibility(N):
    """State the accuracy threshold and why N alone cannot meet it generically."""
    root = isqrt(N)
    return {
        "N_bits": N.bit_length(),
        "quarter_bound_bits": feasible_bound(N).bit_length(),
        "note": ("The lattice recovers p from a reading that pins p within about "
                 "N**(1/4). For balanced N the factor gap p-q is about sqrt(N), "
                 "so a hint like floor(sqrt(p*p-q*q)) is about sqrt(N) in size and "
                 "its required accuracy (N**(1/4)) is a vanishing fraction of it. "
                 "Producing such a reading from N alone is equivalent to factoring; "
                 "only when p-q is already near N**(1/4) (the Fermat regime) does "
                 "sqrt(N) itself supply it."),
    }
