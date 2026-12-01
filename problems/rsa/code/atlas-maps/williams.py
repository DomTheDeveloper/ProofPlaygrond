"""Williams' p+1 factoring method (Lucas-sequence analogue of Pollard p-1).

Pollard p-1 succeeds when p-1 is smooth; Williams p+1 succeeds when p+1 is smooth.
It works in the order-(p+1) subgroup via the Lucas V-sequence

    V_0 = 2,  V_1 = A,  V_{m+n} = V_m V_n - V_{m-n},

with the pair-doubling rules  V_{2k} = V_k^2 - 2,  V_{2k+1} = V_k V_{k+1} - A.
For a seed A with A^2 - 4 a quadratic non-residue mod p, the sequence lives in the
subgroup of order p+1; raising to  M = prod p^e  over prime powers <= B1 lands on
the identity when p+1 is B1-smooth, and then gcd(V_M - 2, N) exposes p. Whether a
given A lands on the p+1 side (vs p-1) depends on p, so a few seeds are tried.

Pure standard library. Stage 1 only (the smooth case this repo's challenges use);
a stage-2 "continuation" would extend reach to one larger prime, as in p-1.
"""
from math import gcd, isqrt, log


def _primes_upto(B):
    if B < 2:
        return []
    sieve = bytearray([1]) * (B + 1)
    sieve[0:2] = b"\x00\x00"
    i = 2
    while i * i <= B:
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * len(sieve[i * i::i])
        i += 1
    return [i for i in range(B + 1) if sieve[i]]


def _lucas_V(A, M, N):
    """V_M mod N for the Lucas sequence with V_1 = A, V_0 = 2 (binary ladder)."""
    if M == 0:
        return 2 % N
    v0, v1 = 2 % N, A % N
    for bit in bin(M)[2:]:
        if bit == "0":
            v1 = (v0 * v1 - A) % N
            v0 = (v0 * v0 - 2) % N
        else:
            v0 = (v0 * v1 - A) % N
            v1 = (v1 * v1 - 2) % N
    return v0


def williams_pp1(n, b1=100000, b2=None, seeds=(2, 5, 6, 8, 11, 23)):
    """Factor n by Williams p+1 (stage 1). Returns (factor, stats).

    `b1` is the smoothness bound; `seeds` are Lucas seeds A tried in turn (each
    gives a 50/50-ish chance of being on the p+1 side for a given p)."""
    stats = {"method": "pp1", "b1": b1, "seeds_tried": 0}
    if n % 2 == 0:
        return 2, stats
    r = isqrt(n)
    if r * r == n:
        return r, stats
    primes = _primes_upto(b1)
    for A in seeds:
        stats["seeds_tried"] += 1
        V = A % n
        # raise through each prime power <= b1
        for p in primes:
            pe = p
            while pe * p <= b1:
                pe *= p
            V = _lucas_V(V, pe, n)
            g = gcd((V - 2) % n, n)
            if 1 < g < n:
                stats["hit_prime"] = p
                return g, stats
            if g == n:
                break  # overshot with this seed; try next
        g = gcd((V - 2) % n, n)
        if 1 < g < n:
            return g, stats
    return None, stats


def _verify():
    out = {}
    # Construct p with p+1 smooth: p+1 = 2 * product of distinct small primes.
    from random import Random
    rng = Random(3)
    sp = [x for x in _primes_upto(2000) if x > 2]

    def smooth_pp1_prime(bits):
        while True:
            m = 2
            used = set()
            while m.bit_length() < bits - 1:
                x = rng.choice(sp)
                if x in used:
                    continue
                used.add(x)
                m *= x
            p = m - 1                       # p + 1 = m is smooth
            if p.bit_length() == bits and all(p % d for d in range(3, 1000, 2) if d * d <= p) and _is_probable(p):
                return p

    def _is_probable(nn):
        if nn < 2:
            return False
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if nn % a == 0:
                return nn == a
        d, s = nn - 1, 0
        while d % 2 == 0:
            d //= 2; s += 1
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            x = pow(a, d, nn)
            if x in (1, nn - 1):
                continue
            for _ in range(s - 1):
                x = x * x % nn
                if x == nn - 1:
                    break
            else:
                return False
        return True

    ok = 0
    for bits in (28, 36, 44):
        p = smooth_pp1_prime(bits)
        q = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        while not _is_probable(q) or q == p:
            q = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        N = p * q
        f, st = williams_pp1(N, b1=5000)
        assert f is not None and 1 < f < N and N % f == 0, (bits, N, st)
        ok += 1
    out["smooth_pp1_factored"] = ok
    # does NOT falsely factor a prime
    f, _ = williams_pp1(10 ** 9 + 7, b1=2000)
    out["prime_returns_none"] = (f is None)
    assert f is None
    return out


if __name__ == "__main__":
    import json
    print(json.dumps(_verify(), indent=2))
    print("Williams p+1 verified: factors smooth-(p+1) semiprimes via the Lucas "
          "sequence; returns None on a prime.")
