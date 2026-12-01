"""CFRAC -- the continued-fraction factorization method (Morrison-Brillhart).

A genuinely different sieve from QS: it does not scan an interval of a quadratic.
It walks the continued-fraction expansion of sqrt(N) by the recurrence

    P_{i+1} = a_i Q_i - P_i,
    Q_{i+1} = (N - P_{i+1}^2) / Q_i,     (exact integer division)
    a_{i+1} = floor((floor(sqrt N) + P_{i+1}) / Q_{i+1}),
    A_{i}   = (a_i A_{i-1} + A_{i-2}) mod N,

whose convergent numerators satisfy the identity

    A_i^2  ==  (-1)^{i+1} Q_{i+1}   (mod N),

and the right side is SMALL: |Q_{i+1}| < 2 sqrt(N). So every CF step hands you a
residue of guaranteed small size for free -- no interval, no polynomial. Factor
the small signed residues over a base, take a GF(2) dependency, and a product of
A_i gives x^2 == y^2 (mod N). This was the champion factoring method before QS
(which keeps its residues small more cheaply); it is included here as the
"recurrence" sieve and a distinct member of the congruence-of-squares family.

Pure standard library; reuses legendre from quadratic_sieve. Honest scope: like
QS it is sub-exponential and does not threaten RSA-sized moduli.
"""
from math import gcd, isqrt, exp, log, sqrt

from quadratic_sieve import legendre
from large_prime_graph import LargePrimeGraph


def _is_prime(n):
    """Deterministic Miller-Rabin for n < 3.2e9 (covers the large-prime bound)."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 7, 61):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _rho_small(v):
    """One Pollard-rho factor of a small composite v (used to split a 2LP cofactor)."""
    if v % 2 == 0:
        return 2
    x = y = 2
    d = 1
    while d == 1:
        x = (x * x + 1) % v
        y = (y * y + 1) % v
        y = (y * y + 1) % v
        d = gcd(abs(x - y), v)
    return None if d == v else d


def _split_le2(v, bound, LB):
    """Large primes of a cofactor v: () if v==1, (P,) one prime <= LB, (P,Q) two
    primes <= LB, or None if unusable for the (double) large-prime variation."""
    if v == 1:
        return ()
    if v <= LB and _is_prime(v):
        return (v,)
    if bound < v <= LB * LB and not _is_prime(v):
        f = _rho_small(v)
        if f is None:
            return None
        cof = v // f
        if _is_prime(f) and _is_prime(cof) and f <= LB and cof <= LB:
            return (f, cof)
    return None


def _auto_bound(N):
    L = log(N)
    LL = log(L)
    B = int(exp(0.5 * sqrt(L * LL)))
    return max(60, min(B, 40000))


def _factor_base(N, bound):
    """Primes p <= bound with (N|p)=1, plus 2 (the primes that can divide Q_i)."""
    fb = [2]
    for p in range(3, bound + 1):
        if all(p % d for d in range(2, isqrt(p) + 1)):
            if N % p == 0:
                return [p], True
            if legendre(N, p) == 1:
                fb.append(p)
    return fb, False


def cfrac(N, *, bound=None, extra=8, max_steps=400000, multiplier=1, seed=0,
          large_prime=True):
    """Factor N by the continued-fraction method. Returns (factor, stats).

    ``large_prime`` controls the large-prime variation (Tier A #3):
      * ``True``/``1`` (default): single large prime -- residues smooth but for one
        leftover prime `P` (base < P <= bound^2) are kept; two partials sharing `P`
        multiply into a full relation (its `P^2` is an even power).
      * ``2``: DOUBLE large prime -- residues with up to two leftover primes are
        edges of a graph whose cycles (found by union-find, `LargePrimeGraph`) are
        products with every large prime to an even power. Strictly more relations.
      * ``False``/``0``: no large-prime partials.
    """
    stats = {"method": "cfrac", "fb_size": 0, "steps": 0, "relations": 0,
             "partials": 0, "two_lp": 0, "combined": 0, "multiplier": multiplier}
    if N % 2 == 0:
        return 2, stats
    g0 = isqrt(N)
    if g0 * g0 == N:
        return g0, stats
    kN = multiplier * N
    bound = _auto_bound(N) if bound is None else bound
    fb, hit = _factor_base(N, bound)
    if hit:
        return fb[0], stats
    pidx = {p: i for i, p in enumerate(fb)}
    nprimes = len(fb)
    stats["fb_size"] = nprimes
    target = nprimes + extra

    g = isqrt(kN)
    P, Q, a = 0, 1, g                 # P_0, Q_0, a_0
    h_prev2, h_prev1 = 1, g % N       # h_{-1}=1, h_0 = a_0
    relations = []       # (h_{i-1} mod N, exps dict, sign)  -- exps may include a P^2
    partials = {}        # leftover prime P -> (h, exps over fb, sign)
    use_graph = (large_prime == 2)
    graph = LargePrimeGraph(N) if use_graph else None
    LB = min(bound * bound, 1 << 24)
    lp_bound = LB if large_prime else 1
    i = 0
    next_check = target               # re-run the linear algebra each time the
    gap = max(16, nprimes // 4)       # pool grows by this much past the last try
    while i < max_steps:
        i += 1
        P = a * Q - P                 # P_i
        Q = (kN - P * P) // Q         # Q_i  (0 < Q_i < 2 sqrt(kN))
        a = (g + P) // Q              # a_i
        stats["steps"] = i
        # identity: h_{i-1}^2 == (-1)^i Q_i (mod N); residue magnitude Q_i, sign (-1)^i
        v = Q
        sign = 0 if i % 2 == 0 else 1
        exps = {}
        for p in fb:
            if v % p == 0:
                e = 0
                while v % p == 0:
                    v //= p
                    e += 1
                exps[p] = e
        if v == 1:                    # Q_i fully smooth over the base
            relations.append((h_prev1, exps, sign))
        elif use_graph:               # double large prime: feed the graph
            lps = _split_le2(v, bound, LB)
            if lps:
                stats["partials" if len(lps) == 1 else "two_lp"] += 1
                full = graph.add({"root": h_prev1, "exps": exps, "sign": sign}, lps)
                if full is not None:
                    relations.append((full["root"], full["exps"], full["sign"]))
                    stats["combined"] += 1
        elif large_prime and bound < v <= lp_bound and _is_prime(v):
            if v in partials:         # combine two partials sharing leftover prime v
                h2, exps2, sign2 = partials[v]
                merged = dict(exps)
                for p, e in exps2.items():
                    merged[p] = merged.get(p, 0) + e
                merged[v] = 2         # v appears once in each -> even power
                relations.append(((h_prev1 * h2) % N, merged, sign ^ sign2))
                stats["combined"] += 1
            else:
                partials[v] = (h_prev1, exps, sign)
                stats["partials"] += 1
        h = (a * h_prev1 + h_prev2) % N   # h_i = a_i h_{i-1} + h_{i-2}
        h_prev2, h_prev1 = h_prev1, h
        # A single GF(2) pass often yields only trivial dependencies (x == +-y
        # mod N), especially at small N where the base is tiny; rather than give
        # up one-shot, accumulate surplus relations and re-solve as the pool grows.
        if len(relations) >= next_check and len(relations) > nprimes:
            stats["relations"] = len(relations)
            f, dsz = _solve(N, relations, fb, pidx)
            if f is not None:
                stats["dependency_size"] = dsz
                return f, stats
            next_check = len(relations) + gap
    stats["relations"] = len(relations)
    if len(relations) > nprimes:
        f, dsz = _solve(N, relations, fb, pidx)
        if f is not None:
            stats["dependency_size"] = dsz
            return f, stats
    return None, stats


def _solve(N, relations, fb, pidx):
    """GF(2) null space over (sign, factor-base primes); (factor|None, dep size).

    Columns are the sign bit plus the odd-exponent base primes; each cleared row
    of the identity-tracked elimination is a product with all-even exponents, so
    x = prod h  and  y = prod p^(e/2)  give x^2 == y^2 (mod N) and gcd(x-y, N)."""
    nprimes = len(fb)
    ncols = nprimes + 1
    rows = []
    for (A, exps, sign) in relations:
        mask = sign
        for p, e in exps.items():
            if e & 1:
                mask ^= 1 << (1 + pidx[p])
        rows.append(mask)
    nrows = len(rows)
    ident = [1 << j for j in range(nrows)]
    used = [False] * nrows
    for col in range(ncols):
        bit = 1 << col
        piv = next((r for r in range(nrows) if not used[r] and rows[r] & bit), None)
        if piv is None:
            continue
        used[piv] = True
        for r in range(nrows):
            if r != piv and rows[r] & bit:
                rows[r] ^= rows[piv]
                ident[r] ^= ident[piv]
    for r in range(nrows):
        if rows[r] != 0:
            continue
        dep = [j for j in range(nrows) if (ident[r] >> j) & 1]
        if not dep:
            continue
        x, total, neg = 1, {}, 0
        for j in dep:
            A, exps, sign = relations[j]
            x = x * A % N
            neg ^= sign
            for p, e in exps.items():
                total[p] = total.get(p, 0) + e
        if neg or any(e & 1 for e in total.values()):
            continue
        y = 1
        for p, e in total.items():
            if e:
                y = y * pow(p, e // 2, N) % N
        f = gcd((x - y) % N, N)
        if 1 < f < N:
            return f, len(dep)
    return None, 0
