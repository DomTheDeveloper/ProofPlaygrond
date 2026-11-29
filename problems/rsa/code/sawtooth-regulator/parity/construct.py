"""Construct comparison semiprimes near a prescribed product by a difference of squares."""
import argparse
import json
from math import gcd, isqrt
from pathlib import Path

from flint import fmpz

HERE = Path(__file__).resolve().parent
TARGET = int(json.loads((HERE / "number-15.json").read_text())["n"])
WHEEL = 3 * 5 * 7 * 11 * 13
FACTOR_BITS = 16
SUFFIX = 448
EXTRA_PRIMES = (17, 19, 23, 29, 31)


def ceildiv(a, b):
    return -(-a // b)


def ceilsqrt(x):
    return isqrt(x) + (isqrt(x) ** 2 < x)


def bounds(n):
    return isqrt(n) + 1, (1 << 1024) - 1


def leaf(n, path):
    left, right = bounds(n)
    for direction in path:
        mid = (left + right) // 2
        if direction == "L":
            right = mid
        else:
            left = mid + 1
    return left, right


def dyadic_root(d, k):
    """One root of an odd square residue modulo 2**k, k >= 3."""
    assert k >= 3 and d % 8 == 1
    r = 1
    for bit in range(3, k):
        if ((d - r * r) >> bit) & 1:
            r += 1 << (bit - 1)
    assert (r * r - d) % (1 << k) == 0
    return r


def crt(equations):
    r, modulus = 0, 1
    for a, m in equations:
        if m == 1:
            continue
        r += modulus * ((a - r) * pow(modulus, -1, m) % m)
        modulus *= m
    return r, modulus


def prime_list(limit):
    primes = []
    for x in range(2, limit + 1):
        if all(x % p for p in primes if p * p <= x):
            primes.append(x)
    return primes


def find_pair(A, u, v, residue, step, low_b, high_b, extra):
    tmin = ceildiv(low_b - residue, step)
    tmax = (high_b - residue) // step
    p0, q0 = (A + residue) // u, (A - residue) // v
    dp, dq = step // u, -(step // v)
    filters = []
    for ell in prime_list(1800):
        banned = set()
        for start, delta in ((p0, dp), (q0, dq)):
            if delta % ell:
                banned.add(-start * pow(delta, -1, ell) % ell)
            elif start % ell == 0:
                return None
        if ell in extra:
            h = (ell - 1) // 2
            target = pow(TARGET, h, ell)
            for t in range(ell):
                if pow((p0 + t * dp) * (q0 + t * dq), h, ell) != target:
                    banned.add(t)
        filters.extend((ell, r) for r in banned)
    survivors = 0
    for first in range(tmin, tmax + 1, 65536):
        count = min(65536, tmax - first + 1)
        ok = bytearray(b"\x01") * count
        for ell, r in filters:
            i = (r - first) % ell
            if i < count:
                ok[i::ell] = bytes((count - 1 - i) // ell + 1)
        i = ok.find(1)
        while i >= 0:
            t = first + i
            p, q = p0 + dp * t, q0 + dq * t
            survivors += 1
            if fmpz(p).is_probable_prime() and fmpz(q).is_probable_prime():
                return dict(p=p, q=q, B=residue + step * t, tested_after_sieve=survivors,
                            progression_positions=t - tmin + 1, positions_available=tmax - tmin + 1)
            i = ok.find(1, i + 1)
    return None


def ratio_for_leaf(n, path):
    left, right = leaf(n, path)
    a, b = left + 2 * (right - left) // 5, left + 3 * (right - left) // 5
    for u in range(1, 100001, 2):
        if gcd(u, WHEEL) != 1:
            continue
        low, high = ceildiv(u * a * a, n), u * b * b // n
        for v in range(low + ((u - low) % 4), high + 1, 4):
            if gcd(u * WHEEL, v) == 1:
                return u, v
    raise ValueError("No slope found")


def make_path(path):
    n = TARGET
    s, h = isqrt(n), isqrt(2 * n)
    prefix_unit = 1 << (2048 - 1028)
    lo = n + 1
    hi = min((n // prefix_unit + 1) * prefix_unit - 1,
             (s + 1) ** 2 - 1, ((h + 1) ** 2 - 1) // 2)
    u, v = ratio_for_leaf(n, path)
    K = (1 << (FACTOR_BITS + 3)) * WHEEL
    pstar = 24 * 137 + 13
    assert gcd(pstar, K) == 1
    qstar = n * pow(pstar, -1, K) % K
    aa, bb = (u * pstar + v * qstar) // 2, (u * pstar - v * qstar) // 2
    stride = (1 << (FACTOR_BITS + 2)) * WHEEL
    floor_a = ceilsqrt(u * v * hi)
    start_a = floor_a + (aa - floor_a) % stride
    for offset in range(256):
        A = start_a + stride * offset
        if gcd(A, u * v) != 1:
            continue
        d = A * A - u * v * n
        r = dyadic_root(d, SUFFIX)
        if (r - bb) % (1 << FACTOR_BITS):
            r = -r
        assert (r - bb) % (1 << FACTOR_BITS) == 0
        res, mod = crt(((r, 1 << (SUFFIX - 1)), (bb, WHEEL), (-A, u), (A, v)))
        low_b, high_b = ceilsqrt(A * A - u * v * hi), isqrt(A * A - u * v * lo)
        found = find_pair(A, u, v, res, mod, low_b, high_b, EXTRA_PRIMES)
        if found:
            p, q = found["p"], found["q"]
            prod = p * q
            assert lo <= prod <= hi and (prod-n) % (1 << SUFFIX) == 0
            assert p > q and p.bit_length() == q.bit_length() == 1024
            assert leaf(prod, path)[0] <= p <= leaf(prod, path)[1]
            assert (p-pstar) % ((1 << FACTOR_BITS) * WHEEL) == 0
            assert (q-qstar) % ((1 << FACTOR_BITS) * WHEEL) == 0
            return dict(label=path, n=prod, A=A, u=u, v=v, **found)
    raise RuntimeError(f"No two primes for {path}")


def save(row):
    dest = HERE / ("case-" + row["label"] + ".json")
    temp = dest.with_suffix(".tmp")
    temp.write_text(json.dumps(row, indent=2) + "\n")
    temp.replace(dest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+")
    for path in parser.parse_args().paths:
        row = make_path(path)
        save(row)
        print(path, row["u"], row["v"], row["progression_positions"], flush=True)
