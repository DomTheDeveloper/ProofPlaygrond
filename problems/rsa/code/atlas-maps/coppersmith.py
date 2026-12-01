"""Coppersmith's method: recover a factor of N from an approximation of it.

Grounded in lean/projects/factor-ratio-bounds/FactorRatioBounds.lean (the ratio
centre -> factor approximation bound) and sawtooth-search/FORMULAS.md section 12
(the LLL / Coppersmith window). If a divisor p of N is known to within an additive
X (e.g. its top ~half bits are known), Coppersmith's univariate method recovers p
in polynomial time by finding the small root x0 = p - p_approx of f(x) = p_approx + x,
which satisfies f(x0) == 0 (mod p). Via Howgrave-Graham, LLL-reduce a lattice of
shifted polynomials so a short vector gives an integer polynomial H with H(x0) = 0
over Z; its integer roots reveal p.

Reach: for a balanced semiprime (p >= N^{1/2}) this tolerates X up to about N^{1/4},
i.e. knowing the top half of p's bits recovers it -- the classic partial-key attack.
It is polynomial time GIVEN that prefix; deriving the prefix from N alone is the hard
part (that is the ratio-centre schedule in factor-ratio-bounds, exponential to cover
an unpromised balanced N). Pure standard library (exact-arithmetic LLL).
"""
from __future__ import annotations

from fractions import Fraction
from math import gcd, isqrt


def lll(basis, delta=Fraction(3, 4)):
    """LLL-reduce integer row vectors (list of list of int). Exact Gram-Schmidt over
    Fraction. Returns the reduced basis as integer rows."""
    B = [list(map(Fraction, row)) for row in basis]
    n = len(B)

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def gram_schmidt():
        Bs, mu = [], [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            vi = list(B[i])
            for j in range(i):
                mu[i][j] = dot(B[i], Bs[j]) / dot(Bs[j], Bs[j]) if any(Bs[j]) else Fraction(0)
                vi = [a - mu[i][j] * b for a, b in zip(vi, Bs[j])]
            Bs.append(vi)
        return Bs, mu

    Bs, mu = gram_schmidt()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = round(mu[k][j])
                B[k] = [a - q * b for a, b in zip(B[k], B[j])]
                Bs, mu = gram_schmidt()
        if dot(Bs[k], Bs[k]) >= (delta - mu[k][k - 1] ** 2) * dot(Bs[k - 1], Bs[k - 1]):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bs, mu = gram_schmidt()
            k = max(k - 1, 1)
    return [[int(x) for x in row] for row in B]


def _poly_mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                r[i + j] += ai * bj
    return r


def _integer_roots(coeffs, bound):
    """Integer roots x with |x| <= bound of a polynomial given low-to-high integer
    coeffs. Exact. Uses SymPy's rational-root routine (handles cryptographic-size
    integer coefficients that would overflow floating point)."""
    while coeffs and coeffs[-1] == 0:
        coeffs = coeffs[:-1]
    if len(coeffs) <= 1:
        return []

    def ev(x):
        acc = 0
        for c in reversed(coeffs):
            acc = acc * x + c
        return acc
    try:
        from sympy import Poly, Symbol
        x = Symbol("x")
        gr = Poly(list(reversed(coeffs)), x).ground_roots()   # {rational_root: multiplicity}
        roots = [int(r) for r in gr if getattr(r, "is_integer", False) and abs(int(r)) <= bound]
        return sorted(set(r for r in roots if ev(r) == 0))
    except Exception:
        # Fallback: bounded exact scan (only when the bound is small).
        if bound <= 2_000_000:
            return sorted(x for x in range(-bound, bound + 1) if ev(x) == 0)
        return []


def coppersmith_high_bits(N, approx, X, m=3, t=1):
    """Recover a factor p of N near `approx` with |p-approx| <= X, via Coppersmith.
    f(x)=approx+x, root mod p. Lattice: N^{m-i} f^i (i=0..m) and x^j f^m (j=1..t).
    Returns a factor p (1<p<N, p|N) or None."""
    N, approx, X = int(N), int(approx), int(X)
    if X < 1:
        return None
    f = [approx, 1]                       # approx + x
    rows = []
    # g_i(x) = N^{m-i} * f(x)^i, degree i, for i = 0..m
    fp = [1]
    polys = []
    for i in range(m + 1):
        polys.append([c * pow(N, m - i) for c in fp])
        fp = _poly_mul(fp, f)
    # h_j(x) = x^j * f(x)^m, degree m+j, for j = 1..t   (fp currently = f^{m+1}; rebuild f^m)
    fm = [1]
    for _ in range(m):
        fm = _poly_mul(fm, f)
    for j in range(1, t + 1):
        polys.append([0] * j + fm)
    dim = m + t + 1
    for p in polys:
        row = [0] * dim
        for k, c in enumerate(p):
            row[k] = c * pow(X, k)        # column k scaled by X^k
        rows.append(row)
    reduced = lll(rows)
    # shortest nonzero vector -> polynomial H(x) (unscale column k by X^k)
    best = min((r for r in reduced if any(r)), key=lambda r: sum(v * v for v in r))
    h = []
    for k, v in enumerate(best):
        xk = pow(X, k)
        h.append(v // xk if xk and v % xk == 0 else v / xk)
    h = [int(c) for c in h]
    for x0 in _integer_roots(h, X):
        p = approx + x0
        g = gcd(p, N)
        if 1 < g < N:
            return g
        if 1 < p < N and N % p == 0:
            return p
    return None


def factor_known_high_bits(N, high, low_unknown_bits, m=3, t=2):
    """Factor N given `high` = a factor with its low `low_unknown_bits` bits zeroed
    (i.e. the top bits known). Convenience wrapper over coppersmith_high_bits."""
    X = 1 << low_unknown_bits
    return coppersmith_high_bits(N, int(high), X, m=m, t=t)


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("N", type=int)
    ap.add_argument("approx", type=int, help="approximation of a factor")
    ap.add_argument("X", type=int, help="bound on |factor - approx|")
    ap.add_argument("-m", type=int, default=3)
    ap.add_argument("-t", type=int, default=2)
    args = ap.parse_args()
    print(coppersmith_high_bits(args.N, args.approx, args.X, m=args.m, t=args.t))
