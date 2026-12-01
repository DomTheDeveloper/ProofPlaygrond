"""Self-Initializing Quadratic Sieve (SIQS) with single-large-prime relations.

Improves on mpqs.py with roadmap items #1 and #3 together, plus a numpy sieve:

 (3) Self-initialization.  One hard modulus A = q_1...q_k serves 2^{k-1}
     polynomials g(x)=(Ax+B)^2-N whose B-values share A, so the per-prime modular
     inverse inv(A,p) is computed ONCE per A and reused for all its polynomials;
     switching polynomial is then inverse-free O(|FB|) root arithmetic instead of
     mpqs's fresh inverse per prime per polynomial.  [Contini 1997]

 (1) Single large primes.  A sieve survivor whose unfactored cofactor is a single
     prime <= B^2 is kept as a PARTIAL relation carrying that prime as an extra
     column; two partials sharing a large prime combine (the prime appears to even
     total power and cancels in the GF(2) nullspace) into usable relations.  This
     roughly doubles the relation yield per unit of sieving.  [Pomerance;
     Lenstra-Manasse 1994]

 (numpy) The log-sieve accumulation acc[root::p] += log p is vectorized over the
     interval, the dominant speedup over mpqs's Python stride loop.

Honest scope: this raises the pure-Python balanced ceiling above mpqs.py's ~140
bits and is faster, but RSA-sized moduli still need double large primes,
block-Lanczos linear algebra (see block_lanczos.py), native code, and ultimately
the Number Field Sieve.  Pure standard library + numpy.  References: Contini 1997
(SIQS); Crandall-Pomerance "Prime Numbers" 6.1; Silverman 1987; Lenstra-Manasse.
"""
from math import gcd, isqrt, log, exp, sqrt
from random import Random

import numpy as np

from quadratic_sieve import tonelli_shanks, legendre
from cfrac import _split_le2
from large_prime_graph import LargePrimeGraph

SIQS_MAX_BITS = 220


def _auto_params(N):
    L = log(N)
    LL = log(L)
    B = int(exp(0.52 * sqrt(L * LL)))
    B = max(200, min(B, 200_000))
    M = min(600_000, max(8_000, B * 10))
    return B, M


def _factor_base(N, bound):
    """[(p, sqrt(N) mod p)] for odd primes p<=bound with (N|p)=1, plus (2,1).
    Returns the sentinel [(p,0)] if some p<=bound divides N."""
    fb = [(2, 1)]
    sieve = bytearray([1]) * (bound + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(bound) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * len(sieve[i * i::i])
    for p in range(3, bound + 1):
        if not sieve[p]:
            continue
        if N % p == 0:
            return [(p, 0)]
        if legendre(N, p) != 1:
            continue
        fb.append((p, tonelli_shanks(N % p, p)))
    return fb


def _choose_A_primes(primes, target_A, rng, kmin=3):
    """Pick distinct odd FB primes whose product is near target_A.  Returns a list
    of their indices into `primes` (>=kmin when possible)."""
    # candidate band: mid-sized FB primes
    lo = max(3, len(primes) // 20)
    hi = len(primes) - 1
    if hi - lo < kmin + 2:
        lo = 1
    idxs = []
    A = 1
    pool = list(range(lo, hi))
    rng.shuffle(pool)
    for i in pool:
        p = primes[i]
        if p == 2:
            continue
        if A * p > target_A * 2 and len(idxs) >= kmin:
            break
        A *= p
        idxs.append(i)
        if A >= target_A and len(idxs) >= kmin:
            break
    return idxs if len(idxs) >= 2 else None


def _batch_2lp(cand, M, A, Bc, N, afacs, starts, pmax, lp_bound, lp2_bound,
               graph, full, combined, stats):
    """Factor all survivors at once by resieving (int64 index tests), then route
    <=2-large-prime cofactors to the double-large-prime graph. Replaces the
    per-survivor big-int trial division that dominates mode-2 at the lowered
    threshold."""
    if cand.size == 0:
        return
    C = (Bc * Bc - N) // A
    xs = [int(i) - M for i in cand.tolist()]
    qvs = [A * x * x + 2 * Bc * x + C for x in xs]
    n = len(qvs)
    exps = [dict.fromkeys(afacs, 1) for _ in range(n)]      # A's primes, once each
    sign = [1 if q < 0 else 0 for q in qvs]
    v = [abs(q) for q in qvs]
    # 2 and the A-primes are not in `starts`; divide them out directly (few).
    for j in range(n):
        val = v[j]
        if val == 0:
            continue
        while val % 2 == 0:
            val //= 2
            exps[j][2] = exps[j].get(2, 0) + 1
        for p in afacs:
            while val % p == 0:
                val //= p
                exps[j][p] += 1
        v[j] = val
    # odd non-A primes: survivor i is divisible by p iff i % p in {start1, start2}.
    for (p, s1, s2) in starts:
        r = cand % p
        for j in np.nonzero((r == s1) | (r == s2))[0].tolist():
            val = v[j]
            if val % p == 0:
                e = 0
                while val % p == 0:
                    val //= p
                    e += 1
                exps[j][p] = exps[j].get(p, 0) + e
                v[j] = val
    for j in range(n):
        if qvs[j] == 0:
            continue
        val = v[j]
        root = (A * xs[j] + Bc) % N
        if val == 1:
            full.append((root, exps[j], sign[j]))
        elif 1 < val <= lp2_bound:
            lps = _split_le2(val, pmax, lp_bound)
            if lps:
                stats["large_primes"] += 1
                fr = graph.add({"root": root, "exps": exps[j], "sign": sign[j]}, lps)
                if fr is not None:
                    combined.append((fr["root"], fr["exps"], fr["sign"]))


def siqs(N, *, B=None, M=None, extra=32, seed=0, selfcheck=True,
         max_polys=None, max_time_polys=400_000, large_prime=1, verbose=False):
    """Factor N by SIQS with single large primes.  Returns (factor, stats).

    Signature is drop-in for the dispatcher: `selfcheck` and `max_polys` (an alias
    for `max_time_polys`) are accepted; `large_prime` 0 disables partials, >=1 keeps
    single large primes. The engine already verifies every returned factor divides N
    and every relation is an exact congruence (see check_siqs.py)."""
    if large_prime is True:
        large_prime = 1
    if max_polys is not None:
        max_time_polys = max_polys
    stats = {"method": "siqs", "fb_size": 0, "interval_M": 0, "relations_full": 0,
             "relations_partial": 0, "relations_combined": 0, "polynomials": 0,
             "A_count": 0, "large_primes": 0, "large_prime_mode": large_prime}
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
    tmem = {p: s for p, s in fb}
    logp = {p: log(p) for p in primes}
    nfb = len(primes)
    pmax = primes[-1]
    lp_bound = pmax * pmax                       # single-large-prime cap B^2
    stats["fb_size"] = nfb
    stats["interval_M"] = M
    rng = Random(seed)
    size = 2 * M + 1
    xs = np.arange(-M, M + 1, dtype=np.int64)
    target_A = max(isqrt(2 * N) // max(1, M), 3)
    # accept survivors whose residual log exceeds (value - cofactor allowance).
    # |q(x)| ~ M*sqrt(N/2) near the center; allow a single large prime <= pmax^2
    # plus a small slack for prime-power/float-log underestimates.
    thresh = log(M) + 0.5 * log(N) - 2.3 * log(pmax)

    # large_prime >= 2: DOUBLE large prime. Admit cofactors up to pmax^3 that split
    # into two primes (each in (pmax, pmax^2]), and let LargePrimeGraph recombine
    # cycles. Only this mode lowers the survivor threshold; 1 (default) is unchanged.
    use_graph = large_prime >= 2
    lp2_bound = lp_bound * pmax if use_graph else lp_bound
    if use_graph:
        thresh -= log(pmax)                      # room for a second large prime

    # relations collected as (root mod N, {prime: exp}, sign in {0,1})
    full = []
    partials = {}                                # large prime -> (root, exps, sign)
    combined = []
    graph = LargePrimeGraph(N) if use_graph else None

    def trial(qval, afacs):
        """Factor |qval| over FB; return (exps_dict_including_A, residue, sign) or None."""
        sign = 1 if qval < 0 else 0
        v = abs(qval)
        exps = {p: 1 for p in afacs}             # A's primes (each once)
        for p in primes:
            if v % p == 0:
                e = 0
                while v % p == 0:
                    v //= p
                    e += 1
                exps[p] = exps.get(p, 0) + e
                if v == 1:
                    break
        return exps, v, sign

    npoly = 0
    target = nfb + extra
    while (len(full) + len(combined)) < target and npoly < max_time_polys:
        a_idx = _choose_A_primes(primes, target_A, rng)
        if a_idx is None:
            continue
        afacs = [primes[i] for i in a_idx]
        A = 1
        for p in afacs:
            A *= p
        k = len(afacs)
        stats["A_count"] += 1
        # B components: B_l with B_l = 0 mod q_j (j!=l), B_l^2 = N mod q_l
        Bl = []
        for ql in afacs:
            al = A // ql
            gamma = (tmem[ql] * pow(al % ql, -1, ql)) % ql
            if gamma > ql // 2:
                gamma = ql - gamma
            Bl.append(al * gamma)
        # per-prime cached inverse of A and the two base roots depend on B
        sieve_primes = [(p, tmem[p]) for p in primes if p != 2 and A % p != 0]
        ainv = {p: pow(A % p, -1, p) for p, _ in sieve_primes}
        afacs_set = set(afacs)

        # enumerate 2^{k-1} sign vectors (fix s_0 = +1 to kill +-B symmetry)
        for mask in range(1 << (k - 1)):
            Bc = Bl[0]
            for l in range(1, k):
                Bc += Bl[l] if (mask >> (l - 1)) & 1 else -Bl[l]
            Bc %= A
            npoly += 1
            acc = np.zeros(size, dtype=np.float32)
            starts = [] if use_graph else None
            for p, sp in sieve_primes:
                ai = ainv[p]
                lpv = logp[p]
                r1 = (ai * (sp - Bc)) % p
                r2 = (ai * (-sp - Bc)) % p
                # positions x in [-M,M] with (Ax+B) ≡ ±sp (mod p): index = (x+M)
                start1 = (r1 + M) % p
                start2 = (r2 + M) % p
                acc[start1::p] += lpv
                if r2 != r1:
                    acc[start2::p] += lpv
                if use_graph:
                    starts.append((p, start1, start2))
            cand = np.nonzero(acc >= thresh)[0]
            if use_graph:
                # DOUBLE large prime, batched: a survivor at index i is divisible by
                # prime p iff i ≡ start (mod p), so we read each survivor's factor
                # primes off cheap int64 index arithmetic instead of big-int dividing
                # every survivor by every prime (the flood that made per-survivor
                # trial division dominate). Then split <=2-prime cofactors to the graph.
                _batch_2lp(cand, M, A, Bc, N, afacs, starts, pmax, lp_bound,
                           lp2_bound, graph, full, combined, stats)
            else:
                for i in cand.tolist():
                    x = i - M
                    qv = A * x * x + 2 * Bc * x + ((Bc * Bc - N) // A)
                    if qv == 0:
                        continue
                    exps, v, sign = trial(qv, afacs)
                    root = (A * x + Bc) % N
                    if v == 1:
                        full.append((root, exps, sign))
                    elif large_prime and v <= lp_bound:
                        # single large prime v (prime, since no FB factor and v<=B^2)
                        if v in partials:
                            r0, e0, s0 = partials[v]
                            g = gcd(v, N)
                            if 1 < g < N:
                                stats["note"] = "large prime divided N"
                                return g, stats
                            vinv = pow(v, -1, N)
                            croot = (root * r0 * vinv) % N
                            cexps = dict(e0)
                            for p, e in exps.items():
                                cexps[p] = cexps.get(p, 0) + e
                            combined.append((croot, cexps, sign ^ s0))
                        else:
                            partials[v] = (root, exps, sign)
            if (len(full) + len(combined)) >= target or npoly >= max_time_polys:
                break
        if verbose:
            print("  A#%d polys=%d full=%d partial=%d combined=%d"
                  % (stats["A_count"], npoly, len(full), len(partials), len(combined)))

    stats["polynomials"] = npoly
    stats["relations_full"] = len(full)
    stats["relations_partial"] = graph.n_edges if use_graph else len(partials)
    stats["relations_combined"] = len(combined)
    if not use_graph:
        stats["large_primes"] = len(partials)

    relations = full + combined
    if len(relations) <= nfb:
        stats["reason"] = "insufficient relations"
        return None, stats

    g = _linear_algebra(N, relations, primes)
    if g:
        return g, stats
    stats["reason"] = "no nontrivial dependency yielded a split"
    return None, stats


def _linear_algebra(N, relations, fb_primes, solver=None):
    """GF(2) nullspace over the prime set (FB + any large primes seen), then turn
    each dependency into a congruence of squares.  `solver` may be a callable
    (rows, ncols) -> list of dependency index-lists; default is dense elimination."""
    prime_set = set(fb_primes)
    for _, exps, _ in relations:
        prime_set.update(exps)
    cols = sorted(prime_set)
    cidx = {p: 1 + i for i, p in enumerate(cols)}    # column 0 = sign
    ncols = 1 + len(cols)

    rows = []
    for (root, exps, sign) in relations:
        mask = sign & 1
        for p, e in exps.items():
            if e & 1:
                mask ^= 1 << cidx[p]
        rows.append(mask)

    deps = (solver or _dense_nullspace)(rows, ncols)
    for dep in deps:
        x_prod, total, neg = 1, {}, 0
        for i in dep:
            root, exps, sign = relations[i]
            x_prod = x_prod * root % N
            neg ^= (sign & 1)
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
            return g
    return None


def _dense_nullspace(rows, ncols):
    """Dense GF(2) elimination; yields nullspace combinations as index lists."""
    rows = list(rows)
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
    out = []
    for rr in range(nrows):
        if rows[rr] == 0 and ident[rr]:
            out.append([i for i in range(nrows) if (ident[rr] >> i) & 1])
    return out


if __name__ == "__main__":
    import argparse
    import json
    import time
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("N", type=int)
    ap.add_argument("-B", type=int, default=None)
    ap.add_argument("-M", type=int, default=None)
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args()
    t = time.perf_counter()
    f, st = siqs(args.N, B=args.B, M=args.M, verbose=args.verbose)
    st["seconds"] = round(time.perf_counter() - t, 3)
    st["factor"] = f
    print(json.dumps(st, indent=1, default=str))
