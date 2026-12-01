"""N-only localisation of the factor sum S = p + q, measured honestly.

The missing-sum decoder turns a value (or a short list) of S into factors:
D = S^2 - 4N, and a square D with correct parity gives p, q (verified by product).
So "how much can we pin S from N alone, cheaply?" is the research question behind
every residue/sawtooth observation here. This module collects the cheap, exact
N-only constraints on S and reports how many bits of S each removes, so any new
observation can be scored the same way.

The constraints, all computable in time polynomial in log N:
  interval   : S in [2*sqrt(N), 2.5*sqrt(N)] for a balanced key (factor ratio <= 4;
               a true equal-bit-length RSA key is tighter, ratio < 2) -- an interval of
               ~ bits(N)/2 bits. This is the starting uncertainty.
  forced     : S == s0 (mod M), a single class, from the degree-1 power-sum congruence
               (power-sum-fibers) combined with the mod-8 and mod-3 charts. M is a
               fixed constant, so this removes a CONSTANT number of bits, independent of N.
  sieve      : for each odd prime l not dividing N, S^2 - 4N must be a square mod l
               (so (p-q)^2 is). This is a NECESSARY residue test. Screening the primes
               up to B removes ~pi(B) bits, but it costs a sieve/search over the
               interval -- that work is exactly the quadratic sieve, subexponential, not free.

Honest bottom line (measured by bench_s_narrowing.py on mirrors where S is known):
the FREE narrowing of S beyond the interval is O(1) bits (the fixed forced modulus);
anything that scales with N is paid for by a subexponential sieve. A cheap N-only
measurement that narrowed S further -- enough to shrink the decode search below
subexponential for a balanced modulus -- would be a factoring breakthrough, and none
is known. This module quantifies the baseline so a candidate can be judged against it.
"""
from __future__ import annotations

from math import gcd, isqrt, log2

from power_congruences import power_charts
from residues import sum_residues, square_table
from crossings import _two_squares, _prime_pair

# Odd primes used for the necessary-square residue sieve on S.
SIEVE_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)


def sum_interval(n):
    """[S_lo, S_hi] guaranteed to contain S = p+q for a balanced N = pq with factor
    ratio at most 4 (covers primes within one bit of each other). S >= 2 sqrt(N)
    always (AM-GM); S <= 2.5 sqrt(N) when p < 4q. A true same-bit-length RSA key has
    ratio < 2, so its S lies in the tighter [2 sqrt(N), 2.1213 sqrt(N)]; this looser
    bound keeps the measurement valid for the one-bit-apart mirrors too. Endpoints are
    padded against integer-root rounding."""
    s_lo = 2 * isqrt(n) - 2
    s_hi = isqrt(25 * n // 4) + 2          # 2.5*sqrt(N), the ratio<=4 bound
    return s_lo, s_hi


def forced_residue(n):
    """A single determined class S == s0 (mod M), M a fixed constant, from the
    degree-1 power-sum congruence refined by the mod-8 and mod-3 factor-sum charts."""
    deg1 = power_charts(n, (1,))["powers"]["1"]
    M, s0 = deg1["max_unit_modulus"], deg1["power_sum_residue"]
    # Refine with (p+q) mod 8 when the public data singles it out, and mod 3.
    two_sq = _two_squares(n, (), 0 if n.bit_length() > 256 else 64)
    pair = _prime_pair(n, two_sq["value"], (), 0)
    if pair is not None and len(pair["possible_sum_mod_8"]) == 1:
        M, s0 = _crt(M, s0, 8, pair["possible_sum_mod_8"][0])
    sums3 = sum_residues(n % 3, 3)
    if len(sums3) == 1:
        M, s0 = _crt(M, s0, 3, sums3[0])
    return M, s0 % M


def _crt(m1, r1, m2, r2):
    """Combine S==r1 (mod m1) and S==r2 (mod m2); on an inconsistency keep the first."""
    g = gcd(m1, m2)
    if (r2 - r1) % g != 0:
        return m1, r1
    lcm = m1 // g * m2
    inv = pow(m1 // g, -1, m2 // g)
    r = (r1 + (m1) * (((r2 - r1) // g * inv) % (m2 // g))) % lcm
    return lcm, r


def sieve_density(n):
    """For each odd sieve prime l not dividing N, the fraction of residues S mod l for
    which S^2 - 4N is a square mod l (a necessary condition). Returns (per-prime list,
    combined bits removed = -sum log2(fraction))."""
    rows = []
    bits = 0.0
    four_n = 4 * n
    for ell in SIEVE_PRIMES:
        if n % ell == 0:
            continue
        flags, _ = square_table(ell)
        allowed = sum(1 for s in range(ell) if flags[(s * s - four_n) % ell])
        frac = allowed / ell
        rows.append((ell, allowed, ell, round(frac, 4)))
        if frac > 0:
            bits += -log2(frac)
    return rows, bits


def locate_sum(n):
    """Full N-only localisation report for S = p + q. Everything here is public."""
    n = int(n)
    s_lo, s_hi = sum_interval(n)
    width = s_hi - s_lo
    M, s0 = forced_residue(n)
    sieve_rows, sieve_bits = sieve_density(n)
    interval_bits = log2(width) if width > 1 else 0.0
    forced_bits = log2(M) if M > 1 else 0.0
    # Free candidates: interval positions in the single forced class.
    free_bits = max(0.0, interval_bits - forced_bits)
    return {
        "bits_N": n.bit_length(),
        "interval": {"low": str(s_lo), "high": str(s_hi), "width_bits": round(interval_bits, 2)},
        "forced": {"modulus": M, "residue": s0, "removes_bits": round(forced_bits, 2)},
        "free_candidates_bits": round(free_bits, 2),
        "sieve": {"primes": [r[0] for r in sieve_rows], "removes_bits_if_applied": round(sieve_bits, 2),
                  "cost": "a sieve/search over the interval; subexponential, not free"},
        "free_narrowing_is_constant_in_N": True,
        "residual_after_free_search_bits": round(free_bits, 2),
    }


def decode_from_sum(n, s):
    """If S = s yields a square discriminant with correct parity, return sorted (q, p)."""
    d2 = s * s - 4 * n
    if d2 < 0:
        return None
    d = isqrt(d2)
    if d * d != d2 or (s - d) % 2:
        return None
    q, p = (s - d) // 2, (s + d) // 2
    if p > 1 and q > 1 and p * q == n:
        return (q, p)
    return None


def try_decode(n, max_screened=1 << 24):
    """Step S in the forced class across the interval, screen each with the residue
    sieve, and square-test the survivors. Returns
      (factors or None, screened, square_tested, exhausted)
    `screened` is the number of interval positions visited -- the real cost, which
    grows like 2^(bits(N)/2). `square_tested` is how many passed the sieve. Succeeds
    cheaply only when the interval is small enough to walk (reachable N)."""
    n = int(n)
    s_lo, s_hi = sum_interval(n)
    M, s0 = forced_residue(n)
    first = s_lo + ((s0 - s_lo) % M)
    flags = {ell: square_table(ell)[0] for ell in SIEVE_PRIMES if n % ell}
    four_n = 4 * n
    screened = square_tested = 0
    s = first
    while s <= s_hi:
        screened += 1
        if screened > max_screened:
            return None, screened, square_tested, False
        ok = True
        for ell, fl in flags.items():
            if not fl[(s * s - four_n) % ell]:
                ok = False
                break
        if ok:
            square_tested += 1
            hit = decode_from_sum(n, s)
            if hit:
                return hit, screened, square_tested, False
        s += M
    return None, screened, square_tested, True


if __name__ == "__main__":
    import argparse
    import json
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("N", type=int)
    ap.add_argument("--decode", action="store_true", help="also try to enumerate+decode (small N only)")
    ap.add_argument("--max-candidates", type=int, default=1 << 20)
    args = ap.parse_args()
    report = locate_sum(args.N)
    if args.decode:
        factors, screened, square_tested, exhausted = try_decode(args.N, args.max_candidates)
        report["decode"] = {"factors": list(factors) if factors else None,
                            "screened": screened, "square_tested": square_tested,
                            "interval_exhausted": exhausted,
                            "note": "screened grows like 2^(bits(N)/2): the exponential wall"}
    print(json.dumps(report, indent=1))
