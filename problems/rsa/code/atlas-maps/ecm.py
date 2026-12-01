"""Lenstra's elliptic curve method (ECM), Montgomery curves.

The roadmap's next factor-discovery backend. Pollard p-1 and p+1 each bet on a
single fixed group order (p-1, p+1); ECM works in the group of an elliptic curve
over F_p, whose order p+1-a_p *varies with the curve*, so it retries curves until
one order is smooth. Its cost depends on the size of the *smallest* factor
(sub-exponential L_p[1/2, sqrt 2]), not on N, which makes it the right tool for a
medium factor (say 20-50 bits here) hiding in a large cofactor -- the regime
where rho is slow and p-1/p+1 need luck.

Honest scope, same as the rest of this work: ECM does NOT make balanced RSA easy.
A balanced modulus has smallest factor ~sqrt(N), so ECM is as hopeless there as
every other method; it shines only when a factor is much smaller than sqrt(N).

Montgomery XZ-only arithmetic (no y), Suyama parametrization, stage 1 and a
simple stage 2, raced over curves. Pure standard library.
"""
from math import gcd, isqrt
from random import Random


def _primes_upto(limit):
    if limit < 2:
        return []
    s = bytearray(b"\x01") * (limit + 1)
    s[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if s[p]:
            s[p * p::p] = bytes((limit - p * p) // p + 1)
    return [i for i, v in enumerate(s) if v]


# --- Montgomery curve XZ arithmetic: By^2 = x^3 + A x^2 + x, A24 = (A+2)/4 ---
def _xdbl(X, Z, A24, n):
    a = (X + Z) % n
    aa = a * a % n
    b = (X - Z) % n
    bb = b * b % n
    c = (aa - bb) % n                 # 4XZ
    X2 = aa * bb % n
    Z2 = c * (bb + A24 * c) % n
    return X2, Z2


def _xadd(Xp, Zp, Xq, Zq, Xd, Zd, n):
    # returns P+Q given the difference P-Q = (Xd:Zd)
    u = (Xp - Zp) * (Xq + Zq) % n
    v = (Xp + Zp) * (Xq - Zq) % n
    add = (u + v) % n
    sub = (u - v) % n
    X = Zd * add % n * add % n
    Z = Xd * sub % n * sub % n
    return X, Z


def _ladder(k, X1, Z1, A24, n):
    """[k](X1:Z1) by the Montgomery ladder."""
    if k == 0:
        return 0, 0
    if k == 1:
        return X1 % n, Z1 % n
    R0 = (X1 % n, Z1 % n)
    R1 = _xdbl(X1, Z1, A24, n)
    for bit in bin(k)[3:]:
        if bit == "1":
            R0 = _xadd(R1[0], R1[1], R0[0], R0[1], X1, Z1, n)
            R1 = _xdbl(R1[0], R1[1], A24, n)
        else:
            R1 = _xadd(R0[0], R0[1], R1[0], R1[1], X1, Z1, n)
            R0 = _xdbl(R0[0], R0[1], A24, n)
    return R0


def _curve(sigma, n):
    """Suyama parametrization: return (A24, X, Z) or a factor found en route."""
    u = (sigma * sigma - 5) % n
    v = (4 * sigma) % n
    X = u * u % n * u % n
    Z = v * v % n * v % n
    # A24 = (v-u)^3 (3u+v) / (16 u^3 v)
    diff = (v - u) % n
    num = diff * diff % n * diff % n * ((3 * u + v) % n) % n
    den = (16 * u % n) * (u * u % n) % n * v % n
    g = gcd(den, n)
    if 1 < g < n:
        return None, g
    if g == n:
        return None, None
    A24 = num * pow(den, -1, n) % n
    return (A24, X, Z), None


def ecm_once(n, B1, B2, sigma):
    """One curve. Returns a proper factor of n, or None, or raises on bad n."""
    data, found = _curve(sigma, n)
    if found is not None:
        return found
    if data is None:
        return None
    A24, X, Z = data
    primes = _primes_upto(B2 if B2 else B1)
    # Stage 1: multiply by every prime power <= B1.
    for p in primes:
        if p > B1:
            break
        pe = p
        while pe <= B1 // p:
            pe *= p
        X, Z = _ladder(pe, X, Z, A24, n)
    g = gcd(Z, n)
    if 1 < g < n:
        return g
    if not B2 or B2 <= B1:
        return None
    # Stage 2: a prime q in (B1, B2] clears the order. Accumulate Z-coordinates.
    Q = (X, Z)
    acc = 1
    hit_primes = [p for p in primes if B1 < p <= B2]
    for i, q in enumerate(hit_primes):
        Xq, Zq = _ladder(q, Q[0], Q[1], A24, n)
        acc = acc * Zq % n
        if i % 64 == 0:
            g = gcd(acc, n)
            if 1 < g < n:
                return g
            if g == n:
                acc = 1
    g = gcd(acc, n)
    if 1 < g < n:
        return g
    return None


def ecm(n, *, b1=11000, b2=None, curves=100, seed=None):
    """Factor search by ECM. Returns (factor, stats).

    Defaults aim at ~25-30 bit factors; raise b1/curves for larger ones
    (B1 ~ e^{sqrt(ln p ln ln p)} curves of cost ~B1 each).
    """
    stats = {"method": "ecm", "curves_tried": 0, "b1": b1, "b2": b2 or b1,
             "winning_sigma": None}
    if n % 2 == 0:
        return 2, stats
    if n % 3 == 0:
        return 3, stats
    r = isqrt(n)
    if r * r == n:
        return r, stats
    if b2 is None:
        b2 = b1 * 50
    rng = Random(seed if seed is not None else 0xECEC ^ (n & 0xFFFFFFFF))
    for _ in range(curves):
        sigma = rng.randrange(6, 1 << 31)
        stats["curves_tried"] += 1
        try:
            f = ecm_once(n, b1, b2, sigma)
        except ValueError:
            f = None   # non-invertible without a gcd hit: skip this curve
        if f is not None and 1 < f < n:
            stats["winning_sigma"] = sigma
            return f, stats
    return None, stats
