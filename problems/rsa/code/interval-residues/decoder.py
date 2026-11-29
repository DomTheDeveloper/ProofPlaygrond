"""Integer reconstruction from a size interval, a residue and unsigned quadratic hints."""
from dataclasses import dataclass
from math import gcd, isqrt, log2, prod

from flint import fmpz_mat, fmpz_poly


@dataclass(frozen=True)
class Hint:
    modulus: int
    linear: int
    constant: int


def balanced_bounds(N):
    lo = isqrt(N // 2)
    lo += 2 * lo * lo < N
    return lo, isqrt(N)


def combine(hints):
    modulus, linear, constant = 1, 0, 0
    for hint in hints:
        m = hint.modulus
        if m <= 1 or gcd(modulus, m) != 1:
            raise ValueError("the hint moduli must be pairwise coprime and greater than one")
        inverse = pow(modulus, -1, m)
        linear += modulus * ((hint.linear - linear) * inverse % m)
        constant += modulus * ((hint.constant - constant) * inverse % m)
        modulus *= m
    return modulus, linear, constant


def from_directions(N, directions):
    hints = []
    for ell, exponent, u, v, e in directions:
        m = ell ** exponent
        inverse = pow(u, -1, m)
        hints.append(Hint(m, -e * inverse % m, -v * N * inverse % m))
    return hints


def coordinate(lo, hi, K, residue):
    if not 1 < lo <= hi or K < 1:
        raise ValueError("invalid interval or explicit modulus")
    residue %= K
    left = -((residue - lo) // K)
    right = (hi - residue) // K
    if right < left:
        return None
    center = (left + right) // 2
    return residue + K * center, max(1, right - center)


def damaged_bound(hints, errors):
    if not 0 <= errors <= len(hints):
        raise ValueError("invalid bound on the number of damaged hints")
    ordered = sorted(h.modulus for h in hints)
    return prod(ordered[:len(hints) - errors])


def best_parameters(N, M, P, agreement, X, dimension):
    """Minimize the proven bound, allowing independent multiplicities for the two moduli."""
    D = dimension
    def margin(s, t):
        determinant = (s * (s + 1) // 2 * log2(N) + t * (t + 1) * log2(M)
                       + D * (D - 1) // 2 * log2(X))
        return (s * log2(P) + t * log2(agreement) - determinant / D
                - 0.5 * log2(D) - (D - 1) / 4)
    return max(((margin(s, t), s, t)
                for s in range(D + 1) for t in range(D // 2 + 1)), key=lambda row: row[0])


def determinant(N, M, X, D, s, t):
    return N ** (s * (s + 1) // 2) * M ** (t * (t + 1)) * X ** (D * (D - 1) // 2)


def guaranteed(N, M, P, A, X, D, s, t):
    det = determinant(N, M, X, D, s, t)
    return D ** (2 * D) * 2 ** (D * (D - 1)) * det ** 4 < (P ** s * A ** t) ** (4 * D)


def centered(value, modulus):
    value %= modulus
    return value - modulus if 2 * value > modulus else value


def polynomials(N, M, linear, constant, K, offset):
    inv_k = pow(K, -1, M)
    f = fmpz_poly([centered((offset ** 2 + linear * offset + constant) * inv_k ** 2, M),
                   centered((2 * offset + linear) * inv_k, M), 1])
    g = fmpz_poly([centered(offset * pow(K, -1, N), N), 1])
    return g, f


def build_basis(N, M, g, f, X, D, s, t):
    """One monic CRT row per degree. Column i carries the scale X^i."""
    gs, fs = [g ** k for k in range(s + 1)], [f ** k for k in range(t + 1)]
    rows = []
    for j in range(D):
        a, b = min(s, j), min(t, j // 2)
        n, m = N ** a, M ** b
        lead = N ** (s - a) * M ** (t - b)
        inverse = pow(n, -1, m)
        row = [0] * D
        for i in range(j):
            gi, fi = i - (j - a), i - (j - 2 * b)
            gn = int(gs[a][gi]) % n if gi >= 0 else 0
            fm = int(fs[b][fi]) % m if fi >= 0 else 0
            c = centered(gn + n * ((fm - gn) * inverse % m), n * m)
            row[i] = c * lead * X ** i
        row[j] = lead * X ** j
        rows.append(row)
    assert prod(row[j] for j, row in enumerate(rows)) == determinant(N, M, X, D, s, t)
    return fmpz_mat(rows)


def recover(N, hints, *, errors=0, interval=None, K=2, residue=1, dimension_limit=36, certificate=None):
    """List all in-range prime divisors satisfying the requested agreement promise.

    A certified exclusion is conditional on the hint-agreement bound. Returned divisors
    are always checked by ordinary division, regardless of the source of the hints.
    """
    lo, hi = interval or balanced_bounds(N)
    coord = coordinate(lo, hi, K, residue)
    if coord is None:
        return [], {"status": "empty interval"}
    offset, X = coord
    M, linear, constant = combine(hints)
    if gcd(K, M * N) != 1 or gcd(M, N) != 1:
        raise ValueError("expected K, M and N pairwise coprime")
    A = damaged_bound(hints, errors)
    for D in range(3, dimension_limit + 1):
        margin, s, t = best_parameters(N, M, lo, A, X, D)
        if margin > -0.01 and guaranteed(N, M, lo, A, X, D, s, t):
            break
    else:
        return [], {"status": "outside determinant bound"}
    g, f = polynomials(N, M, linear, constant, K, offset)
    matrix = build_basis(N, M, g, f, X, D, s, t)
    reduced, transform = matrix.lll(delta=0.99, eta=0.51, transform=True)
    assert transform * matrix == reduced
    row = [int(reduced[0, j]) for j in range(D)]
    norm = sum(map(abs, row))
    assert 0 < norm < lo ** s * A ** t
    scales = [X ** j for j in range(D)]
    assert all(c % scale == 0 for c, scale in zip(row, scales))
    polynomial = fmpz_poly([c // scale for c, scale in zip(row, scales)])
    if certificate is not None:
        rows = []
        for j in range(D):
            a, b = min(s, j), min(t, j // 2)
            lead = N ** (s - a) * M ** (t - b)
            lift = [int(matrix[j, i]) // (lead * scales[i]) for i in range(j + 1)]
            rows.append((j, a, b, int(transform[0, j]), lift))
        certificate.update(rows=rows, short=[c // scale for c, scale in zip(row, scales)],
                           g=list(map(int, g)), f=list(map(int, f)), M=M, linear=linear,
                           constant=constant, lo=lo, hi=hi, X=X, offset=offset, K=K,
                           s=s, t=t, D=D, agreement=A)
    factors = []
    for root, _ in polynomial.roots():
        candidate = offset + K * int(root)
        if lo <= candidate <= hi and 1 < candidate < N and N % candidate == 0:
            factors.append(candidate)
    return sorted(set(factors)), dict(status="short row verified", dimension=D, s=s, t=t,
        M_bits=M.bit_length(), guaranteed_agreement_bits=A.bit_length(), radius_bits=X.bit_length(),
        row_degree=polynomial.degree(), norm_bits=norm.bit_length(),
        limit_bits=(lo ** s * A ** t).bit_length(), theoretical_margin_bits=round(margin, 3))
