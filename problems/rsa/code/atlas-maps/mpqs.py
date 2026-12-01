"""Multiple-Polynomial Quadratic Sieve (MPQS).

Single-polynomial QS (quadratic_sieve.py) sieves one polynomial Q(x)=(x+a)^2-N
whose values grow with |x|, so smoothness thins out far from the center and the
interval cannot be widened cheaply. MPQS instead uses *many* polynomials

    g(x) = (A x + B)^2 - N = A*(A x^2 + 2 B x + C),   B^2 = N (mod A), C=(B^2-N)/A,

with A ~ sqrt(2N)/M so that |g(x)/A| stays ~ M*sqrt(N/2) -- small -- across the
whole interval [-M, M]. Each polynomial yields relations densely; switching
polynomials, not widening one interval, is how yield is kept high. This raises
the practical ceiling and speed over single-polynomial QS.

A relation is (A x + B)^2 = A*q(x) (mod N) with q(x)=A x^2+2 B x+C smooth over
the factor base; since A is itself a product of factor-base primes, A*q(x) is
smooth, and a GF(2) dependency makes a product of them a square -> x^2=y^2 mod N.

Honest scope unchanged: this reaches larger balanced semiprimes than single-poly
QS in pure Python, but RSA-sized balanced moduli still require SIQS/native code
and ultimately the Number Field Sieve. Pure standard library. References:
Silverman 1987 (MPQS); Pomerance; Contini (SIQS); Crandall-Pomerance.
"""
from math import gcd, isqrt, log, exp, sqrt
from random import Random

from quadratic_sieve import tonelli_shanks, legendre


def _auto_params(N):
    L = log(N)
    LL = log(L)
    B = int(exp(0.48 * sqrt(L * LL)))      # MPQS tolerates a smaller base than single-poly
    B = max(100, min(B, 80000))
    M = min(400000, max(4000, B * 8))
    return B, M


MPQS_MAX_BITS = 170


def _factor_base(N, bound):
    """(p, sqrt(N) mod p) for odd primes p<=bound with (N|p)=1, plus 2."""
    fb = [(2, 1)]
    for p in range(3, bound + 1):
        if not all(p % d for d in range(2, isqrt(p) + 1)):
            continue
        if N % p == 0:
            return [(p, 0)]  # p | N: immediate factor signalled by caller
        if legendre(N, p) != 1:
            continue
        fb.append((p, tonelli_shanks(N % p, p)))
    return fb


def mpqs(N, *, B=None, M=None, extra=24, max_polys=20000, seed=0):
    """Factor N by MPQS. Returns (factor, stats)."""
    stats = {"method": "mpqs", "fb_size": 0, "interval_M": 0, "relations": 0,
             "polynomials": 0}
    if N % 2 == 0:
        return 2, stats
    r = isqrt(N)
    if r * r == N:
        return r, stats
    if B is None and N.bit_length() > MPQS_MAX_BITS:
        stats["skipped"] = "beyond MPQS range"
        return None, stats
    autoB, autoM = _auto_params(N)
    B = autoB if B is None else B
    M = autoM if M is None else M
    fb = _factor_base(N, B)
    if len(fb) == 1 and fb[0][1] == 0:
        return fb[0][0], stats           # a factor-base prime divides N
    primes = [p for p, _ in fb]
    sqrt_mod = {p: s for p, s in fb}
    pidx = {p: i for i, p in enumerate(primes)}
    nprimes = len(primes)
    stats["fb_size"] = nprimes
    stats["interval_M"] = M
    logp = {p: log(p) for p in primes}
    rng = Random(seed)

    # primes eligible to build A from (mid-range, odd, not tiny, not too large)
    target_a = max(3, isqrt(2 * N) // max(1, M))
    a_pool = [p for p in primes if p > 3 and p < B and p > 7]
    if not a_pool:
        a_pool = [p for p in primes if p > 2]

    def make_poly():
        # A ~ target_a as a product of distinct pool primes
        A, facs = 1, []
        pool = a_pool[:]
        rng.shuffle(pool)
        for p in pool:
            if A >= target_a:
                break
            if A * p > target_a * 4:
                continue
            A *= p
            facs.append(p)
        if len(facs) < 2:
            return None
        # B with B^2 = N (mod A) via CRT over the (odd) prime factors of A
        B_ = 0
        Acc = 1
        for q in facs:
            rq = sqrt_mod[q]
            # CRT merge: find B_ mod Acc*q
            inv = pow(Acc % q, -1, q)
            t = ((rq - B_) * inv) % q
            B_ = B_ + Acc * t
            Acc *= q
        B_ %= A
        if (B_ * B_ - N) % A != 0:
            return None
        C = (B_ * B_ - N) // A
        return A, B_, C, set(facs)

    relations = []
    target = nprimes + extra
    npoly = 0
    while len(relations) < target and npoly < max_polys:
        poly = make_poly()
        npoly += 1
        if poly is None:
            continue
        A, Bc, C, afacs = poly
        size = 2 * M
        acc = [0.0] * size
        # sieve odd primes p >= 3, p not dividing A (p|A handled in trial division)
        for p, sp in fb:
            if p == 2 or p in afacs:
                continue
            lp = logp[p]
            inva = pow(A % p, -1, p)
            for sign in (sp, p - sp):
                x0 = ((sign - Bc) * inva - (-M)) % p
                for i in range(x0, size, p):
                    acc[i] += lp
        aqf = {p: 1 for p in afacs}   # A's own factorization (each exponent 1)
        logA = sum(logp[p] for p in afacs)
        for i in range(size):
            x = i - M
            q = A * x * x + 2 * Bc * x + C
            if q == 0:
                continue
            aq = abs(q)
            if acc[i] < log(aq) - 2.2 * logp[primes[-1]]:
                continue
            v = aq
            exps = dict(aqf)   # start with A's primes
            sign = 1 if q < 0 else 0
            for p in primes:
                if v % p == 0:
                    e = 0
                    while v % p == 0:
                        v //= p
                        e += 1
                    exps[p] = exps.get(p, 0) + e
            if v == 1:
                root = (A * x + Bc) % N
                relations.append((root, exps, sign))
        stats["polynomials"] = npoly
        stats["relations"] = len(relations)
        # dedup is unlikely across random polynomials; skip for speed

    if len(relations) <= nprimes:
        return None, stats

    ncols = nprimes + 1
    rows = []
    for (root, exps, sign) in relations:
        mask = sign
        for p, e in exps.items():
            if e & 1:
                mask ^= 1 << (1 + pidx[p])
        rows.append(mask)
    nrows = len(rows)
    ident = [1 << i for i in range(nrows)]
    used = [False] * nrows
    for col in range(ncols):
        bit = 1 << col
        piv = next((rr for rr in range(nrows) if not used[rr] and rows[rr] & bit), None)
        if piv is None:
            continue
        used[piv] = True
        for rr in range(nrows):
            if rr != piv and rows[rr] & bit:
                rows[rr] ^= rows[piv]
                ident[rr] ^= ident[piv]
    for rr in range(nrows):
        if rows[rr] != 0:
            continue
        dep = [i for i in range(nrows) if (ident[rr] >> i) & 1]
        if not dep:
            continue
        x_prod, total, neg = 1, {}, 0
        for i in dep:
            root, exps, sign = relations[i]
            x_prod = x_prod * root % N
            neg ^= sign
            for p, e in exps.items():
                total[p] = total.get(p, 0) + e
        if neg or any(e & 1 for e in total.values()):
            continue
        y = 1
        for p, e in total.items():
            if e:
                y = y * pow(p, e // 2, N) % N
        g = gcd((x_prod - y) % N, N)
        if 1 < g < N:
            stats["dependency_size"] = len(dep)
            return g, stats
    return None, stats
