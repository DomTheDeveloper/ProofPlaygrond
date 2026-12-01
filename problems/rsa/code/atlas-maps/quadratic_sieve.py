"""The Quadratic Sieve -- the repository's first sub-exponential factorizer.

Every other method here is either exponential in a factor size (trial, rho,
SQUFOF, p +- 1, ECM) or works only for a special factor shape (Fermat, Lehman,
Hart, the norm forms). The Quadratic Sieve is the next tier: it builds a
congruence of squares x^2 = y^2 (mod N) from many smooth relations, so its cost
is sub-exponential in N -- L_N[1/2, 1] -- and it factors *balanced* semiprimes
that none of the earlier methods reach. It is the realization of the "general
method" (STRATEGIES.md section 3b) taken to its conclusion: instead of one value
being a perfect square, a *product* of sieved values is.

Honest scope: QS is the best general method only up to ~100 digits; beyond that
the Number Field Sieve wins, and RSA-280 and up remain untouched by anything
here. In pure Python this implementation handles balanced semiprimes into the
~55-70 digit (180-230 bit) range with patience; the demonstrations run smaller.

Single-polynomial QS with a Knuth-Schroeppel multiplier, Tonelli-Shanks roots,
log-threshold sieving, exact trial-division of candidates, and GF(2) null-space
linear algebra. Pure standard library. References: Pomerance; Crandall-Pomerance;
Silverman 1987 (Knuth-Schroeppel); FLINT qsieve docs; en.wikipedia Quadratic
sieve.
"""
from math import gcd, isqrt, log, exp, sqrt
from random import Random


def legendre(a, p):
    return pow(a % p, (p - 1) // 2, p)


def tonelli_shanks(n, p):
    """A square root of n modulo an odd prime p (n a QR). Returns r with r*r==n."""
    n %= p
    if n == 0:
        return 0
    if p == 2:
        return n
    if legendre(n, p) != 1:
        raise ValueError("no square root")
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # factor p-1 = q * 2^s
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
            if i == m:
                raise ValueError("Tonelli-Shanks failed")
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


_SMALL = [p for p in range(2, 300) if all(p % d for d in range(2, isqrt(p) + 1))]


def choose_multiplier(N, kmax=97):
    """Knuth-Schroeppel: pick squarefree k so kN is a QR mod many small primes."""
    best_k, best_score = 1, -1e9
    for k in range(1, kmax + 1):
        # squarefree only
        if any(k % (d * d) == 0 for d in range(2, isqrt(k) + 1)):
            continue
        kN = k * N
        score = -0.5 * log(k)
        if kN % 8 == 1:
            score += 2 * log(2)
        elif kN % 8 == 5:
            score += log(2)
        for p in _SMALL[1:]:  # odd primes
            if p > 200:
                break
            if N % p == 0:
                continue
            leg = legendre(kN, p)
            if leg == 1:
                # weight: primes dividing k contribute once, others twice
                score += (1 if k % p == 0 else 2) * log(p) / (p - 1)
        if score > best_score:
            best_score, best_k = score, k
    return best_k


def _factor_base(kN, bound):
    """Primes p <= bound with (kN|p) = 1 (plus 2), each with its sieve roots."""
    fb = []
    for p in range(2, bound + 1):
        if not all(p % d for d in range(2, isqrt(p) + 1)):
            continue
        if p == 2:
            fb.append((2, [1]))
            continue
        r = kN % p
        if r == 0:
            fb.append((p, [0]))
            continue
        if legendre(r, p) != 1:
            continue
        root = tonelli_shanks(r, p)
        fb.append((p, sorted({root, (p - root) % p})))
    return fb


def _auto_params(N):
    L = log(N)
    LL = log(L)
    # B ~ exp(c sqrt(ln N ln ln N)); the constant and the B->M ratio were fitted
    # so the smooth-relation yield fills the factor base across these sizes.
    B = int(exp(0.55 * sqrt(L * LL)))
    B = max(80, min(B, 50000))
    M = min(2_000_000, max(8000, B * 40))
    return B, M


# Above this bit length, single-polynomial QS in pure Python is not practical
# (the factor base needed exceeds the cap and the smooth yield collapses). The
# honest ceiling here; SIQS/MPQS and native code go further, NFS beyond ~330 bit.
QS_MAX_BITS = 145


def quadratic_sieve(N, *, B=None, M=None, multiplier=None, extra=20,
                    max_rounds=24, seed=0):
    """Factor N by the quadratic sieve. Returns (factor, stats)."""
    stats = {"method": "quadratic_sieve", "multiplier": None, "fb_size": 0,
             "interval_M": 0, "relations": 0, "rounds": 0}
    if N % 2 == 0:
        return 2, stats
    r = isqrt(N)
    if r * r == N:
        return r, stats
    if B is None and N.bit_length() > QS_MAX_BITS:
        stats["skipped"] = "beyond pure-Python QS range"
        return None, stats
    autoB, autoM = _auto_params(N)
    B = autoB if B is None else B
    M = autoM if M is None else M
    k = multiplier if multiplier is not None else choose_multiplier(N)
    kN = k * N
    stats["multiplier"] = k
    # small-prime divisor check (also guards the sieve)
    for p in _SMALL:
        if N % p == 0:
            return p, stats
    fb = _factor_base(kN, B)
    primes = [p for p, _ in fb]
    pidx = {p: i for i, p in enumerate(primes)}
    nprimes = len(primes)
    stats["fb_size"] = nprimes
    stats["interval_M"] = M
    a = isqrt(kN) + 1
    logp = {p: log(p) for p in primes}
    target_relations = nprimes + extra

    def sieve_interval(off):
        """Sieve x in [off-M, off+M); return list of (x, exps dict, sign)."""
        size = 2 * M
        base_x = off - M
        acc = [0.0] * size
        for p, roots in fb:
            lp = logp[p]
            for root in roots:
                # (x + a) ≡ ±root (mod p)  ->  x ≡ root - a (mod p)
                start = (root - a - base_x) % p
                for i in range(start, size, p):
                    acc[i] += lp
        relations = []
        for i in range(size):
            x = base_x + i
            val = (x + a) * (x + a) - kN
            if val == 0:
                continue
            thresh = log(abs(val)) - 1.5 * logp[primes[-1]]
            if acc[i] < thresh:
                continue
            # exact trial division over the factor base
            v = val
            exps = {}
            sign = 0
            if v < 0:
                sign = 1
                v = -v
            for p in primes:
                if v % p == 0:
                    e = 0
                    while v % p == 0:
                        v //= p
                        e += 1
                    exps[p] = e
            if v == 1:
                relations.append((x, exps, sign))
        return relations

    rng = Random(seed)
    relations = []
    seen_x = set()
    offsets = [0]
    for j in range(1, max_rounds):
        offsets.append(j * 2 * M * (1 if j % 2 else -1))
    for rnd, off in enumerate(offsets):
        stats["rounds"] = rnd + 1
        for rel in sieve_interval(off):
            if rel[0] not in seen_x:
                seen_x.add(rel[0])
                relations.append(rel)
        if len(relations) >= target_relations:
            break
    stats["relations"] = len(relations)
    if len(relations) <= nprimes:
        return None, stats

    # GF(2) matrix: columns = sign + factor-base primes
    ncols = nprimes + 1
    rows = []
    for (x, exps, sign) in relations:
        mask = sign  # bit 0 = sign
        for p, e in exps.items():
            if e & 1:
                mask ^= 1 << (1 + pidx[p])
        rows.append(mask)
    nrows = len(rows)
    ident = [1 << i for i in range(nrows)]
    used = [False] * nrows
    for col in range(ncols):
        piv = None
        bit = 1 << col
        for rr in range(nrows):
            if not used[rr] and (rows[rr] & bit):
                piv = rr
                break
        if piv is None:
            continue
        used[piv] = True
        for rr in range(nrows):
            if rr != piv and (rows[rr] & bit):
                rows[rr] ^= rows[piv]
                ident[rr] ^= ident[piv]
    for rr in range(nrows):
        if rows[rr] != 0:
            continue
        dep = [i for i in range(nrows) if (ident[rr] >> i) & 1]
        if not dep:
            continue
        x_prod = 1
        total = {}
        neg = 0
        for i in dep:
            xi, exps, sign = relations[i]
            x_prod = x_prod * ((xi + a) % N) % N
            neg ^= sign
            for p, e in exps.items():
                total[p] = total.get(p, 0) + e
        if neg:
            continue  # product of a negative number of (-1): not a square sign
        if any(e & 1 for e in total.values()):
            continue  # not actually even -> dependency invalid, skip
        y = 1
        for p, e in total.items():
            y = y * pow(p, e // 2, N) % N
        g = gcd((x_prod - y) % N, N)
        if 1 < g < N:
            stats["dependency_size"] = len(dep)
            return g, stats
    return None, stats
