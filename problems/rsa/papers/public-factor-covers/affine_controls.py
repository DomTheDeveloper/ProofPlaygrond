"""Replay certified 4,096-bit weighted and geometric controls and small exact checks."""

from itertools import combinations_with_replacement
from math import gcd, isqrt, prod
from pathlib import Path
import re
import subprocess
import sys
from time import perf_counter

from affine_cover import recover


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def pocklington(n, factors):
    """factors maps each proven prime divisor to (exponent, Pocklington witness)."""
    f = prod(l**e for l, (e, _) in factors.items())
    if n <= 2 or (n-1) % f or f*f <= n:
        return False
    return all(trial_prime(l) and e > 0 and pow(w, n-1, n) == 1
               and gcd(pow(w, (n-1)//l, n)-1, n) == 1
               for l, (e, w) in factors.items())


def weighted_fixture():
    q = (5 << 2045) + (870 << 1024) + 1
    f = 65537 << 1010
    p = f*((2*q-1+f//2)//f) + 1
    if not (pocklington(q, {2: (1024, 3)}) and
            pocklington(p, {2: (1010, 7), 65537: (1, 2)})):
        raise ArithmeticError("weighted certificate failed")
    return p, q


def geometric_fixture():
    d = 31
    u = ((11 << (2048-16*d-4-1025)) + 134698) << 1025
    q, p = (a**(2*d)*u+1 for a in (256, 257))
    if not all(pocklington(r, {2: (1025, 3)}) for r in (p, q)):
        raise ArithmeticError("geometric certificate failed")
    return p, q


def check_fixture(kind, p, q, expected_index):
    n = p*q
    if n.bit_length() != 4096:
        raise ArithmeticError("unexpected product width")
    s = isqrt(n)
    s += int(s*s < n)
    if isqrt(s*s-n)**2 == s*s-n:
        raise ArithmeticError("ordinary first Fermat checkpoint hit")
    start = perf_counter()
    proc = subprocess.run([sys.executable, str(Path(__file__).with_name("affine_cover.py")), str(n)],
                          check=True, capture_output=True, text=True)
    elapsed = perf_counter() - start
    matched = re.fullmatch(r"p=(\d+) q=(\d+) method=(\w+) index=(\d+)\s*", proc.stdout)
    if (matched is None or tuple(map(int, matched.groups()[:2])) != (p, q)
            or matched.group(3) != kind or int(matched.group(4)) != expected_index):
        raise ArithmeticError("incorrect N-only recovery")
    print(f"N_bits={n.bit_length()} p_bits={p.bit_length()} q_bits={q.bit_length()} "
          f"method={kind} index={expected_index} gap_bits={(p-q).bit_length()} "
          f"double_gap_bits={abs(p-2*q).bit_length()} cli_seconds={elapsed:.6f}")


def small_checks():
    primes = [x for x in range(3, 200) if trial_prime(x)]
    hits = misses = 0
    for q, p in combinations_with_replacement(primes, 2):
        n = p*q
        # A valid square at the first checkpoint represents a factorization
        # of 2N. Enumerate every divisor pair to compute an independent oracle.
        t = 2*n
        lo = isqrt(4*t)
        lo += int(lo*lo < 4*t)
        predicted = any(t % a == 0 and a+t//a == lo and
                        gcd(t//a, n) in (p, q) for a in range(1, isqrt(t)+1))
        found = recover(n, "weighted")
        if bool(found) != predicted or (found and (found.p, found.q) != (p, q)):
            raise ArithmeticError("small weighted comparison failed")
        hits += predicted
        misses += not predicted
        if recover(n, "geometric") is not None:
            raise ArithmeticError("small geometric miss failed")
    # Exhaust all hidden indices for small u. The factors can be composite
    # here; exact multiplication still certifies every reported split.
    for d in range(1, 50):
        for u in range(1, 12):
            n = (256**(2*d)*u+1)*(257**(2*d)*u+1)
            result = recover(n, "geometric")
            if result is None or result.p*result.q != n or result.q <= 1 or result.index > d:
                raise ArithmeticError("geometric menu comparison failed")
    print(f"small_weighted_hits={hits} small_weighted_misses={misses} "
          f"small_geometric_misses={hits+misses} geometric_constructed={49*11}")


if __name__ == "__main__":
    check_fixture("weighted", *weighted_fixture(), 1)
    check_fixture("geometric", *geometric_fixture(), 31)
    small_checks()
