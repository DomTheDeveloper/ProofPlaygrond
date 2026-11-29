"""Product-only boundary tests and a size-and-residue rule for proposing quadratic hints."""
from functools import lru_cache
from hashlib import shake_256
from math import gcd, isqrt
from decoder import balanced_bounds

BASES = tuple(x for x in range(3, 400, 2)
              if all(x % d for d in range(3, isqrt(x) + 1, 2)))[:64]
HEIGHT = 8191


@lru_cache(None)
def schedule():
    result = []
    for ell in BASES:
        m, h = ell, 1
        while m * ell <= HEIGHT ** 3:
            m *= ell
            h += 1
        roots = {z * z % ell: z for z in range(1, (ell + 1) // 2)}
        result.append((ell, h, m, roots))
    return result


def split_boundary(N, length=None):
    """Compare boundary segments of the balanced Pascal interval. Count all hit types."""
    length = N.bit_length() if length is None else length
    if N < 4 or length < 1:
        raise ValueError("expected a positive test length and N >= 4")
    a, b = isqrt(N), isqrt(2 * N)
    first = {}
    left = right = 1
    for h in range(1, length + 1):
        x, y = a + h, b + h
        left, right = left * x % N, right * y % N
        forced = a + b + h + 1
        delta = right + left if h % 2 else right - left
        for kind, value in (("endpoint", x * y), ("reflection", forced), ("difference", delta)):
            divisor = gcd(N, value)
            if 1 < divisor < N and kind not in first:
                first[kind] = (h, divisor)
    return first


def lifted_pair(row, N, powers):
    ell, exponent, m, roots = powers
    _, _, u, v, e = row
    discriminant = e * e + 4 * u * v * N
    x = roots.get(discriminant % ell)
    if x is None or (u * v) % ell == 0:
        return None
    step = ell
    derivative = pow(2 * x, -1, ell)
    for _ in range(1, exponent):
        x += ((discriminant - x * x) // step * derivative % ell) * step
        step *= ell
    inverse = pow(2 * u, -1, m)
    return sorted(((e + x) * inverse % m, (e - x) * inverse % m))


def local_score(N, m, roots, centers):
    """Closest ordinary product among admissible lifts at three prescribed size estimates."""
    best = None
    stride = 2 * m
    for r in roots:
        if r % 2 == 0:
            r += m
        qres = N * pow(r, -1, m) % m
        qres += m if qres % 2 == 0 else 0
        for center in centers:
            p_trial = r + stride * ((center - r + m) // stride)
            residual = (N - p_trial * qres) % (stride * p_trial)
            residual = min(residual, stride * p_trial - residual)
            if best is None or residual * best[1] < best[0] * p_trial:
                best = (residual, p_trial)
    return best


def propose(N, candidates=8):
    """Generate two public portfolios, the first proposal and the lowest product error."""
    if not 1 <= candidates <= 64:
        raise ValueError("expected between 1 and 64 proposals per prime")
    lo, hi = balanced_bounds(N)
    if lo <= 2 * max(v[2] for v in schedule()):
        raise ValueError("the fixed public proposal schedule is calibrated for large inputs")
    centers = [lo + (hi - lo) * i // 6 for i in (1, 3, 5)]
    encoded = N.to_bytes((N.bit_length() + 7) // 8, "big")
    raw, selected = [], []
    for item in schedule():
        ell, h, m, _ = item
        if N % ell == 0:
            raise ValueError("auxiliary modulus already shares a divisor with N")
        attempts = 0
        seen = 0
        best = None
        chosen = None
        while seen < candidates and attempts < 4096:
            digest = shake_256(encoded + ell.to_bytes(2, "big") + attempts.to_bytes(4, "big")).digest(6)
            attempts += 1
            u, v, e = (int.from_bytes(digest[i:i+2], "big") for i in (0, 2, 4))
            row = [ell, h, 1 + 2 * (u % 4096), 1 + 2 * (v % 4096), 4 * ((e % 4095) - 2047)]
            roots = lifted_pair(row, N, item)
            if roots is None:
                continue
            if seen == 0:
                raw.append(row)
            err = local_score(N, m, roots, centers)
            if best is None or err[0] * best[1] < best[0] * err[1]:
                best, chosen = err, row
            seen += 1
        if seen < candidates:
            raise ValueError("proposal attempt limit reached")
        selected.append(chosen)
    return raw, selected
