"""Self-Initializing Quadratic Sieve (SIQS) -- Tier A #1.

MPQS pays O(|factor base|) to compute the sieve roots of every new polynomial.
SIQS shares one expensive leading coefficient A = q_1...q_s across the whole
family of 2^(s-1) polynomials obtained from the sign choices in

    B = sum_l  eps_l * B_l,   B_l = N (mod q_l),  B_l = 0 (mod q_j != l),

and walks that family in Gray-code order so consecutive B differ in one sign,
B -> B +- 2 B_j. The roots then update in O(1) per factor-base prime:

    soln_{1,2}(p) = a_inv_p * (+- t_p - B) (mod p),   a_inv_p = A^{-1} (mod p),
    switching B by Delta: soln -= a_inv_p * Delta (mod p).

That is the SIQS speedup: polynomial switching drops from O(|FB|) to O(1) per
prime. Relation form is MPQS's: (A x + B)^2 = A * Q(x) (mod N) with
Q(x) = A x^2 + 2 B x + C, C = (B^2 - N)/A, smooth over the base (A is a product
of base primes). GF(2) null space -> x^2 = y^2 (mod N) -> gcd.

Honest scope: raises the balanced ceiling over MPQS; a strong C implementation of
this reaches ~100 digits, pure Python less. RSA-sized balanced moduli still need
NFS and beyond. References: Contini, "Factoring integers with the self-
initializing quadratic sieve" (1997); Silverman 1987; Pomerance.
"""
from math import gcd, isqrt, log, exp, sqrt
from random import Random

from quadratic_sieve import tonelli_shanks, legendre
from cfrac import _is_prime


def _auto_params(N):
    L = log(N)
    LL = log(L)
    B = int(exp(0.47 * sqrt(L * LL)))
    B = max(120, min(B, 120000))
    M = min(600000, max(5000, B * 12))
    return B, M


SIQS_MAX_BITS = 200


def _factor_base(N, bound):
    fb = [(2, 1)]
    for p in range(3, bound + 1):
        if not all(p % d for d in range(2, isqrt(p) + 1)):
            continue
        if N % p == 0:
            return [(p, 0)]
        if legendre(N, p) == 1:
            fb.append((p, tonelli_shanks(N % p, p)))
    return fb


def _choose_a_primes(primes, sqrt_mod, target_a, rng, N):
    """Pick distinct mid-range base primes whose product ~ target_a (>= 3 of them)."""
    pool = [p for p in primes if 400 < p < 0.9 * primes[-1] and p > 2]
    if len(pool) < 3:
        pool = [p for p in primes if p > 2]
    # aim for s primes near target_a**(1/s)
    s = max(3, min(len(pool), round(log(target_a) / log(max(500, pool[len(pool) // 2])))))
    for _ in range(200):
        chosen, A = [], 1
        cand = pool[:]
        rng.shuffle(cand)
        for p in cand:
            if len(chosen) >= s:
                break
            if A * p <= target_a * 3:
                chosen.append(p)
                A *= p
        if len(chosen) >= 3 and target_a // 3 <= A <= target_a * 3:
            return sorted(chosen), A
    # fallback: any 3 distinct
    chosen = pool[:3]
    A = 1
    for p in chosen:
        A *= p
    return sorted(chosen), A


def siqs(N, *, B=None, M=None, extra=24, max_polys=60000, seed=0, selfcheck=True,
         large_prime=True):
    """Factor N by SIQS. Returns (factor, stats).

    With ``large_prime`` (Tier A #3 on the dominant sieve), a sieve value smooth
    but for one leftover prime P (base < P <= bound^2) is kept as a partial; two
    partials sharing P combine into a full relation (its P^2 is an even power).
    """
    stats = {"method": "siqs", "fb_size": 0, "interval_M": 0, "relations": 0,
             "polynomials": 0, "a_values": 0, "partials": 0, "combined": 0}
    if N % 2 == 0:
        return 2, stats
    r = isqrt(N)
    if r * r == N:
        return r, stats
    if B is None and N.bit_length() > SIQS_MAX_BITS:
        stats["skipped"] = "beyond SIQS range"
        return None, stats
    aB, aM = _auto_params(N)
    B = aB if B is None else B
    M = aM if M is None else M
    fb = _factor_base(N, B)
    if len(fb) == 1 and fb[0][1] == 0:
        return fb[0][0], stats
    primes = [p for p, _ in fb]
    sqrt_mod = {p: s for p, s in fb}
    pidx = {p: i for i, p in enumerate(primes)}
    nprimes = len(primes)
    stats["fb_size"] = nprimes
    stats["interval_M"] = M
    logp = {p: log(p) for p in primes}
    rng = Random(seed)
    target_a = max(3, isqrt(2 * N) // max(1, M))
    size = 2 * M
    relations = []
    partials = {}
    lp_bound = min(B * B, 1 << 26) if large_prime else 1
    seen = set()
    target = nprimes + extra
    npoly = 0
    checked_roots = False

    while len(relations) < target and npoly < max_polys:
        afacs, A = _choose_a_primes(primes, sqrt_mod, target_a, rng, N)
        aset = set(afacs)
        s = len(afacs)
        # B_l and per-prime inverses
        Bl = []
        for q in afacs:
            Aq = A // q
            gamma = (sqrt_mod[q] * pow(Aq % q, -1, q)) % q
            Bl.append(Aq * gamma)
        B0 = sum(Bl)                               # all +signs
        a_inv = {}
        Bainv = [dict() for _ in afacs]            # 2*B_l * A^{-1} mod p (not needed; use direct)
        for p, tp in fb:
            if p in aset:
                continue
            ai = pow(A % p, -1, p)
            a_inv[p] = ai
        stats["a_values"] += 1
        # Gray-code walk over 2^(s-1) sign vectors; eps[0] fixed +1
        eps = [1] * s
        Bcur = B0
        nvec = 1 << (s - 1)
        logA = sum(logp[p] for p in afacs)
        aqf = {p: 1 for p in afacs}
        prev_gray = 0
        # initial roots from scratch
        soln = {}
        for p, tp in fb:
            if p in aset:
                continue
            ai = a_inv[p]
            soln[p] = [(ai * (tp - Bcur)) % p, (ai * (-tp - Bcur)) % p]
        for ivec in range(nvec):
            if ivec > 0:
                gray = ivec ^ (ivec >> 1)
                changed = gray ^ prev_gray
                j = changed.bit_length() - 1         # flipped bit -> A-prime index (1-based position)
                # bit position b corresponds to afacs[b+1] (position 0 fixed)
                li = j + 1
                newbit = (gray >> j) & 1
                # eps[li] flips: +1->-1 if newbit==1 else -1->+1
                old = eps[li]
                eps[li] = -1 if newbit else 1
                delta = (eps[li] - old) * Bl[li]     # change in B
                Bcur += delta
                for p, tp in fb:
                    if p in aset:
                        continue
                    d = (a_inv[p] * delta) % p
                    s0, s1 = soln[p]
                    soln[p] = [(s0 - d) % p, (s1 - d) % p]
                prev_gray = gray
            else:
                prev_gray = 0
            # self-check the roots once
            if selfcheck and not checked_roots:
                for p, tp in fb:
                    if p in aset:
                        continue
                    ai = a_inv[p]
                    exp0 = [(ai * (tp - Bcur)) % p, (ai * (-tp - Bcur)) % p]
                    assert sorted(soln[p]) == sorted(exp0), (p, soln[p], exp0, Bcur)
                checked_roots = True
            C = (Bcur * Bcur - N) // A
            # sieve
            acc = [0.0] * size
            for p, tp in fb:
                if p == 2 or p in aset:
                    continue
                lp = logp[p]
                for root in soln[p]:
                    x0 = (root + M) % p
                    for i in range(x0, size, p):
                        acc[i] += lp
            thr_base = 2.3 * logp[primes[-1]]
            for i in range(size):
                x = i - M
                q = A * x * x + 2 * Bcur * x + C
                if q == 0:
                    continue
                aq = abs(q)
                if acc[i] < log(aq) - thr_base:
                    continue
                v = aq
                exps = dict(aqf)
                sign = 1 if q < 0 else 0
                for p in primes:
                    if v % p == 0:
                        e = 0
                        while v % p == 0:
                            v //= p
                            e += 1
                        exps[p] = exps.get(p, 0) + e
                if v == 1:
                    root = (A * x + Bcur) % N
                    if root not in seen:
                        seen.add(root)
                        relations.append((root, exps, sign))
                elif large_prime and B < v <= lp_bound and _is_prime(v):
                    root = (A * x + Bcur) % N
                    if v in partials:
                        r2, exps2, sign2 = partials[v]
                        merged = dict(exps)
                        for p, e in exps2.items():
                            merged[p] = merged.get(p, 0) + e
                        merged[v] = 2          # even power -> invisible to GF(2) parity
                        relations.append((root * r2 % N, merged, sign ^ sign2))
                        stats["combined"] += 1
                    else:
                        partials[v] = (root, exps, sign)
                        stats["partials"] += 1
            npoly += 1
            stats["polynomials"] = npoly
            stats["relations"] = len(relations)
            if len(relations) >= target or npoly >= max_polys:
                break

    if len(relations) <= nprimes:
        return None, stats
    return _linear_algebra(N, relations, primes, pidx, stats)


def _linear_algebra(N, relations, primes, pidx, stats):
    ncols = len(primes) + 1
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
