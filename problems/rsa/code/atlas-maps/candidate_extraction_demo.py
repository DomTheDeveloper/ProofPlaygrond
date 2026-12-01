"""Empirical demonstration of the candidate-location wall (task-1 harness).

Three ways to extract a factor from the weighted-sum / modular-hyperbola picture,
run across balanced / close / unbalanced geometries, logging full cost
(construction + extraction + verification). The point is NOT to beat anything --
it is to see, with data, that:

  * sieve and streaming-CRT both scan the width-W interval: work ~ N^(1/2),
    and the residue filter is a CONSTANT-FACTOR reduction (same slope);
  * meet-in-the-middle (Pollard-Strassen, 1976) reorganizes the search into
    ~N^(1/4) giant steps -- the sqrt-of-search -- but each step costs a block
    product, so naive wall time stays N^(1/2); with fast multipoint evaluation
    the total is Õ(N^(1/4)). Either way it is exponential in the bit length and
    only reproduces a 50-year-old bound (beaten by Harvey's N^(1/5)).
  * close factors are trivial: the sieve finds them at candidate ~1.

Balanced interval width W ~ 0.121*sqrt(N); each odd prime cuts surviving
sum-residues by (ell+chi)/2ell ~ 1/2. Standard library + residues.sum_residues.
"""
from math import gcd, isqrt, log2
from random import Random

from residues import sum_residues


def _sqmask(m):
    v = 0
    for x in range(m):
        v |= 1 << (x * x % m)
    return v


_M64, _M63, _M65, _M11 = _sqmask(64), _sqmask(63), _sqmask(65), _sqmask(11)


def is_square(n):
    if n < 0:
        return None
    if not (_M64 >> (n & 63) & 1 and _M63 >> (n % 63) & 1
            and _M65 >> (n % 65) & 1 and _M11 >> (n % 11) & 1):
        return None
    r = isqrt(n)
    return r if r * r == n else None


def _prime(n, rng):
    import strategies as S
    while True:
        x = rng.randrange(1 << (n - 1), 1 << n) | 1
        if S.is_probable_prime(x):
            return x


def make_semiprime(bits, geometry, rng):
    """Return (N, p, q) for the requested geometry at the given N bit length."""
    fb = bits // 2
    if geometry == "close":
        p = _prime(fb, rng)
        q = p
        while q == p:
            q = p
            cand = p + rng.randrange(2, 200) * 2
            import strategies as S
            while not S.is_probable_prime(cand):
                cand += 2
            q = cand
        p, q = sorted((p, q))
    elif geometry == "unbalanced":
        small = max(10, fb // 2 - 4)
        p = _prime(small, rng)
        q = _prime(bits - small, rng)
        p, q = sorted((p, q))
    else:  # balanced
        p = _prime(fb, rng)
        q = _prime(fb, rng)
        while q == p:
            q = _prime(fb, rng)
        p, q = sorted((p, q))
    return p * q, p, q


# --- strategy 1: sieve the sum interval --------------------------------------
def sieve_sum(N, cap):
    """Scan sums s upward from ceil(2 sqrt N); a factor when s^2-4N is a square."""
    s = 2 * isqrt(N)
    if s * s < 4 * N:
        s += 1
    scanned = tests = 0
    while scanned < cap:
        d = is_square(s * s - 4 * N)
        tests += 1
        scanned += 1
        if d is not None:
            p = (s - d) // 2
            if 1 < p < N and N % p == 0:
                return p, scanned, tests
        s += 1
    return None, scanned, tests


# --- strategy 2: streaming CRT (same scan, residue-filtered tests) -----------
def streaming_crt_sum(N, cap, moduli=(3, 5, 7, 11, 13, 17, 19, 23)):
    allowed = []
    M = 1
    for ell in moduli:
        if N % ell == 0:
            continue
        allowed.append((ell, set(sum_residues(N % ell, ell))))
        M *= ell
    s = 2 * isqrt(N)
    if s * s < 4 * N:
        s += 1
    scanned = tests = 0
    while scanned < cap:
        scanned += 1
        if all((s % ell) in a for ell, a in allowed):   # residue filter
            tests += 1
            d = is_square(s * s - 4 * N)
            if d is not None:
                p = (s - d) // 2
                if 1 < p < N and N % p == 0:
                    return p, scanned, tests, M
        s += 1
    return None, scanned, tests, M


# --- strategy 3: meet-in-the-middle (Pollard-Strassen block gcd) -------------
def mitm_pollard_strassen(N):
    """Smallest factor via ~N^(1/4) giant steps (block products + gcd).

    Block i = {iL+1, ..., iL+L}; gcd(prod(block) mod N, N) catches a factor in
    that block. L = ceil(N^(1/4)) so L^2 >= sqrt(N) covers all factors <= sqrt N.
    blocks (giant steps) ~ N^(1/4); multiplications ~ L^2 ~ N^(1/2) (naive).
    """
    L = isqrt(isqrt(N)) + 1
    blocks = mults = 0
    i = 0
    while i * L < isqrt(N) + L:
        prod = 1
        for j in range(1, L + 1):
            prod = prod * ((i * L + j) % N) % N
            mults += 1
        blocks += 1
        g = gcd(prod, N)
        if 1 < g < N:
            return g, blocks, mults
        if g == N:                        # block straddled both factors: refine
            for j in range(1, L + 1):
                g = gcd((i * L + j) % N, N)
                if 1 < g < N:
                    return g, blocks, mults
        i += 1
    return None, blocks, mults


def fit_slope(points):
    """Least-squares slope of log2(cost) vs bits, over (bits, cost) with cost>0."""
    pts = [(b, log2(c)) for b, c in points if c and c > 0]
    if len(pts) < 2:
        return None
    n = len(pts)
    sx = sum(b for b, _ in pts)
    sy = sum(y for _, y in pts)
    sxx = sum(b * b for b, _ in pts)
    sxy = sum(b * y for b, y in pts)
    denom = n * sxx - sx * sx
    return (n * sxy - sx * sy) / denom if denom else None


def main():
    import argparse, json, platform
    from time import perf_counter
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--max-bits", type=int, default=44)
    ap.add_argument("--samples", type=int, default=3)
    ap.add_argument("--json", type=str)
    args = ap.parse_args()
    rng = Random(20261201)
    sizes = [b for b in range(20, args.max_bits + 1, 4)]

    def cap_for(b, geom):
        # balanced/close: enough to reach the true sum (~N^1/2/4 above 2*sqrt N).
        # unbalanced: the sum is ~q (far above 2*sqrt N), so the sum-sieve is the
        # wrong tool; cap it low to show it fails fast (MITM handles that geometry).
        if geom == "unbalanced":
            return 20000
        return 6 * (1 << (b // 2)) + 2000

    results = {"balanced": [], "close": [], "unbalanced": []}
    print(f"{'geom':<11} {'bits':>4} {'sieve_scan':>11} {'crt_scan/test':>16} "
          f"{'mitm_blocks':>12} {'mitm_mults':>11}")
    print("-" * 74)
    for geom in ("balanced", "close", "unbalanced"):
        for b in sizes:
            acc = {"sieve_scan": 0, "sieve_tests": 0, "crt_scan": 0, "crt_tests": 0,
                   "mitm_blocks": 0, "mitm_mults": 0}
            for _ in range(args.samples):
                N, p, q = make_semiprime(b, geom, rng)
                cap = cap_for(b, geom)
                fs, s_scan, s_test = sieve_sum(N, cap)
                fc, c_scan, c_test, M = streaming_crt_sum(N, cap)
                fm, m_blocks, m_mults = mitm_pollard_strassen(N)
                assert fs is None or N % fs == 0
                assert fm is not None and N % fm == 0, (N, fm)
                acc["sieve_scan"] += s_scan; acc["sieve_tests"] += s_test
                acc["crt_scan"] += c_scan; acc["crt_tests"] += c_test
                acc["mitm_blocks"] += m_blocks; acc["mitm_mults"] += m_mults
            row = {"bits": b, **{k: v // args.samples for k, v in acc.items()}}
            print(f"{geom:<11} {b:>4} {row['sieve_scan']:>11} "
                  f"{row['crt_scan']:>7}/{row['crt_tests']:<8} "
                  f"{row['mitm_blocks']:>12} {row['mitm_mults']:>11}")
            results[geom].append(row)

    bal = results["balanced"]
    slopes = {
        "sieve_scan_vs_bits": fit_slope([(r["bits"], r["sieve_scan"]) for r in bal]),
        "crt_scan_vs_bits": fit_slope([(r["bits"], r["crt_scan"]) for r in bal]),
        "mitm_blocks_vs_bits": fit_slope([(r["bits"], r["mitm_blocks"]) for r in bal]),
        "mitm_mults_vs_bits": fit_slope([(r["bits"], r["mitm_mults"]) for r in bal]),
    }
    top = bal[-1]
    filter_reduction = top["crt_scan"] / max(1, top["crt_tests"])
    print("\nlog2(cost) vs bits slope on BALANCED inputs (cost ~ 2^(slope*bits) = N^slope):")
    for k, v in slopes.items():
        tag = "   (~0.25 => N^1/4, the sqrt-of-search)" if "blocks" in k else "   (~0.50 => N^1/2)"
        print(f"  {k:<24} {v:.3f}{tag}")
    print(f"  CRT filter: scan == sieve scan; disc-tests reduced ~{filter_reduction:.0f}x "
          f"(constant factor, not a slope change)")
    print("\nSieve and streaming-CRT both scale ~N^1/2; the CRT filter only lowers the")
    print("constant (fewer tests than scans), not the exponent. MITM giant-step COUNT")
    print("scales ~N^1/4 (Pollard-Strassen's sqrt-of-search); its mult count is still")
    print("~N^1/2 (naive block products; fast multipoint eval would reach Õ(N^1/4)).")
    print("All exponential in bit length. Close factors: sieve finds at candidate ~1.")
    if args.json:
        rec = {"results": results, "balanced_slopes": slopes,
               "python": platform.python_version()}
        open(args.json, "w").write(json.dumps(rec, indent=2))
        print(f"wrote {args.json}")


if __name__ == "__main__":
    main()
