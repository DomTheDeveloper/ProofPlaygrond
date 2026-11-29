#!/usr/bin/env python3
"""
quadratic_sieve.py: the Fermat parabolas used the way that actually scales.

Fermat waits for one depth Q(x) = x^2 - kN to be a perfect square. The quadratic
sieve instead keeps every depth that is SMOOTH (factors over the primes up to a
bound B) and multiplies a subset into a square, giving X^2 = Y^2 (mod N) and a
factor from gcd(X - Y, N). It never needs the one exact level, so it does not
depend on the factors' ratio the way the weighted-parabola "first level" trick
does.

Two sieves live here:
  factor(N, large_prime=False)  one polynomial, full relations only (the toy).
  factor(N, large_prime=True)   single-large-prime variation: also keep "partial"
                                 relations whose cofactor is one prime p, B < p < B^2.
                                 Two partials with the same leftover prime multiply
                                 into a full relation (the leftover squares out).
The speed benefit depends on the input and the time spent checking candidates.
Both pick a Knuth-Schroeppel multiplier k (the weighted-level idea: work
with kN so that more small primes divide the depths).

This is a one-polynomial classroom sieve. Run `python quadratic_sieve.py` for
the comparison table, or `python quadratic_sieve.py --estimate 512 1024 2048
4096` for sizing estimates without allocating a sieve. Needs NumPy.
"""
from __future__ import annotations

import math
import random
from math import gcd, isqrt
from typing import Dict, List, Optional, Tuple

import numpy as np


def _is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _primes_upto(n: int) -> List[int]:
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = False
    return [int(v) for v in np.flatnonzero(s)]


def _multiplier(N: int) -> int:
    """Knuth-Schroeppel: the small k for which small primes divide x^2 - kN most often."""
    best, best_score = 1, -1e9
    odd = _primes_upto(300)[1:]
    for k in (1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31,
              33, 34, 35, 37, 38, 39, 41, 42, 43, 46, 47, 51, 53, 55, 57, 59):
        kN = k * N
        s = -0.5 * math.log(k) + {1: 2.0, 7: 1.0, 3: 0.5, 5: 0.5}.get(kN % 8, 0.0) * math.log(2)
        for p in odd:
            if k % p == 0:
                s += math.log(p) / p
            elif pow(kN % p, (p - 1) // 2, p) == 1:
                s += 2 * math.log(p) / (p - 1)
        if s > best_score:
            best, best_score = k, s
    return best


def _resolve(rel, rels, modulus) -> Tuple[int, int]:
    """Multiply a relation's chosen rows into (X mod N, product of Q)."""
    X, prodQ = 1, 1
    for i in rel:
        X = X * rels[i][0] % modulus
        prodQ *= rels[i][1]
    return X, prodQ


def _default_bound(log_n: float) -> int:
    return max(60, int(1.1 * math.exp(0.5 * math.sqrt(log_n * math.log(log_n)))))


def _log_depths(start, kN, size):
    """Evaluate positive-depth log scores without subtracting two rounded squares."""
    depth = start * start - kN
    twice = 2 * start
    if max(depth.bit_length(), (twice + size).bit_length() + size.bit_length()) < 1020:
        offsets = np.arange(size, dtype=np.float64)
        values = float(depth) + offsets * (float(twice) + offsets)
        return np.log(np.maximum(values, 2.0))
    # math.log accepts Python integers beyond the float64 range.
    return np.fromiter((math.log(max(2, depth + i * (twice + i))) for i in range(size)),
                       dtype=np.float64, count=size)


def factor(N: int, B: Optional[int] = None, large_prime: bool = True,
           block: int = 1 << 16, extra: int = 8, max_values: int = 10 ** 9, *,
           stats: Optional[dict] = None, max_prime_array_bytes: Optional[int] = None
           ) -> Tuple[int, int, int, int]:
    """
    Factor an odd composite N (not a perfect power). Returns
    (factor, values_examined, factor_base_size, relations_combined).
    The second result is the final accepted position in the successful pass.
    Pass an empty stats dictionary for cumulative sieve slots, candidate checks
    and passes, including repeats. max_values limits cumulative sieve slots.
    max_prime_array_bytes optionally limits the single boolean prime mask,
    excluding other allocations. Assess the width estimates before large runs.
    """
    N = int(N)
    if block < 1 or max_values < 0 or extra < 0 or (B is not None and B < 2):
        raise ValueError("require block >= 1, B >= 2, extra >= 0 and max_values >= 0")
    if max_prime_array_bytes is not None and max_prime_array_bytes < 0:
        raise ValueError("prime-array budget must be nonnegative")
    if stats is None:
        stats = {}
    stats.update(slots=0, candidates=0, passes=0)
    if N < 4 or _is_probable_prime(N):
        raise ValueError("N must be an odd composite")
    r = isqrt(N)
    if r * r == N:
        return r, 0, 0, 0
    lnN = math.log(N)
    if B is None:
        B = _default_bound(lnN)
    def check_mask(bound):
        size = bound + 1  # np.bool_ has itemsize 1
        if size > np.iinfo(np.intp).max or (max_prime_array_bytes is not None and size > max_prime_array_bytes):
            raise OverflowError(f"prime mask alone requires {size} bytes")
    check_mask(max(B, 2000))
    for p in _primes_upto(max(B, 2000)):
        if N % p == 0 and p < N:
            return p, 0, 0, 0
    k = _multiplier(N)
    kN = k * N
    m = isqrt(kN) + 1

    while True:
        check_mask(B)
        stats["passes"] += 1
        fb = [p for p in _primes_upto(B) if kN % p == 0 or p == 2 or pow(kN % p, (p - 1) // 2, p) == 1]
        logp = {p: math.log(p) for p in fb}
        roots = {p: [t for t in range(p) if (t * t - kN) % p == 0] for p in fb}
        index = {p: i for i, p in enumerate(fb)}
        lp_bound = B * B
        fulls: List[Tuple[int, int, int]] = []          # (X, Q, parity-vector)
        partials: Dict[int, Tuple[int, int, int]] = {}  # leftover prime -> one partial
        need = len(fb) + extra
        start = m
        last_x = [m]                                     # real sieve position of the last relation kept

        def consume(x: int) -> None:
            stats["candidates"] += 1
            Q = x * x - kN
            v, vec = Q, 0
            for p in fb:
                if v % p == 0:
                    e = 0
                    while v % p == 0:
                        v //= p
                        e += 1
                    if e & 1:
                        vec ^= 1 << index[p]
                    if v == 1:
                        break
            if v == 1:
                fulls.append((x, Q, vec))
                last_x[0] = x
            # All primes <= B that can divide this depth have been exhausted.
            # A composite residual would have to exceed B squared.
            elif large_prime and 1 < v < lp_bound:
                if v in partials:                        # combine two partials on the same leftover
                    x2, Q2, vec2 = partials[v]
                    fulls.append((x * x2 % N, Q * Q2, vec ^ vec2))
                    last_x[0] = x
                else:
                    partials[v] = (x, Q, vec)

        while len(fulls) < need:
            size = min(block, max_values - stats["slots"])
            if size <= 0:
                raise RuntimeError("cumulative max_values sieve-slot limit reached")
            if start - m >= 80 * block and len(fulls) < need // 4:
                break                                    # B too small; grow it
            acc = np.zeros(size)
            for p in fb:
                lp = logp[p]
                for t in roots[p]:
                    acc[(t - start) % p::p] += lp
            thresh = _log_depths(start, kN, size) - (2.3 if large_prime else 1.6) * math.log(B)
            stats["slots"] += size
            for idx in np.flatnonzero(acc >= thresh):
                consume(start + int(idx))
                if len(fulls) >= need:
                    break
            start += size
        if len(fulls) >= need:
            break
        B = int(B * 1.7)

    examined = last_x[0] - m + 1
    rels = fulls
    basis: Dict[int, Tuple[int, int]] = {}               # Gaussian elimination over GF(2)
    deps: List[int] = []
    for i, (_, _, vec) in enumerate(rels):
        v, combo = vec, 1 << i
        while v:
            piv = v.bit_length() - 1
            if piv in basis:
                bv, bc = basis[piv]
                v ^= bv
                combo ^= bc
            else:
                basis[piv] = (v, combo)
                break
        if v == 0:
            deps.append(combo)
    for combo in deps:
        rows = [i for i in range(len(rels)) if combo >> i & 1]
        X, prodQ = _resolve(rows, rels, N)
        Y = isqrt(prodQ)
        if Y * Y != prodQ:
            continue
        g = gcd(X % N - Y % N, N)
        if 1 < g < N:
            return g, examined, len(fb), len(rows)
    raise RuntimeError("no nontrivial dependency; rerun with a larger 'extra'")


def _demo() -> None:
    import time
    rng = random.Random(2026)

    def rand_prime(bits: int) -> int:
        while True:
            v = rng.randrange(1 << (bits - 1), 1 << bits)
            if _is_probable_prime(v):
                return v

    print(f"{'bits':>4}  {'Fermat values':>16} | {'plain QS values':>15} {'secs':>6} | "
          f"{'large-prime values':>18} {'secs':>6}  {'span ratio':>10} {'time ratio':>10}")
    for bits in (50, 60, 70, 80, 90, 100):
        p, q = rand_prime(bits // 2), rand_prime(bits // 2)
        while q == p:
            q = rand_prime(bits // 2)
        N = p * q
        fermat = (p + q) // 2 - isqrt(N)
        t0 = time.perf_counter(); g0, e0, _, _ = factor(N, large_prime=False); a0 = time.perf_counter() - t0
        t0 = time.perf_counter(); g1, e1, _, _ = factor(N, large_prime=True); a1 = time.perf_counter() - t0
        assert g0 in (p, q) and g1 in (p, q)
        print(f"{N.bit_length():>4}  {fermat:>16,} | {e0:>15,} {a0:>6.2f} | {e1:>18,} {a1:>6.2f}  "
              f"{e0 / max(e1,1):>9.2f}x {a0 / a1:>9.2f}x")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description="Quadratic sieve classroom benchmark")
    parser.add_argument("--estimate", nargs="+", type=int, metavar="BITS",
                        help="show the default bound range; each mask needs B+1 bytes")
    args = parser.parse_args()
    if args.estimate:
        print("bits  B_min  B_max  min_mask_bytes  max_mask_bytes")
        for bits in args.estimate:
            if bits < 3:
                parser.error("bit length must be at least 3")
            lo = _default_bound((bits-1) * math.log(2))
            hi = _default_bound(bits * math.log(2))
            print(bits, lo, hi, max(lo, 2000)+1, max(hi, 2000)+1)
    else:
        _demo()
