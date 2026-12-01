"""Candidate-location scoring harness for the factor sum S = p + q.

The review's decisive question for any N-only "locator" is: does the selection
pay for itself? This measures exactly that. For fresh semiprimes with known
factors (ground truth only), it scores cheap EXACT necessary conditions on S as
candidate-location filters over a sum window:

  parity   : S even (both factors odd primes)
  residue  : S^2 - 4N is a square mod each small prime l not dividing N
             (|{compatible S mod l}| = (l + legendre(N,l))/2 -- the atlas count)
  congruence: a^S == a^{N+1} (mod N) for small bases a  (FORMULAS.md sec 10)

It reports, per input: the raw even-candidate count, the count after each stage,
the shrink factors, whether the true S survives, and a pay-for-itself ratio
(expensive per-candidate tests saved by the cheap residue pre-filter, per unit
of its own cost). This is a measurement instrument, not a factoring attempt:
every input's factors are known and used only to score the locator. It makes no
claim to locate S cheaply for hard (large-window) inputs, and it quantifies
precisely where the constant-factor filtering stops helping.

Pure standard library. See CANDIDATE-LOCATION.md for the findings and the honest
ranking of the exact hilo comparators this sits beside.
"""
from math import isqrt, gcd
from time import perf_counter

SMALL_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n):
    n += 1
    if n <= 2:
        return 2
    if n % 2 == 0:
        n += 1
    while not is_prime(n):
        n += 2
    return n


def make_semiprime(bits, gap_bits):
    """N = p*q with p>q, q ~ 2^(bits/2), and p ~ q + 2^gap_bits.

    gap_bits small => balanced-close (Fermat-easy); gap_bits ~ bits/2 => skewed.
    """
    q = next_prime((1 << (bits // 2)) + (bits * 131 % 1009))
    p = next_prime(q + (1 << gap_bits))
    return p * q, p, q


def legendre(n, p):
    r = pow(n % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def residue_ok(S, N):
    for l in SMALL_PRIMES:
        if N % l == 0:
            continue
        if pow((S * S - 4 * N) % l, (l - 1) // 2, l) == l - 1:  # nonresidue
            return False
    return True


def is_true_square(x):
    if x < 0:
        return False
    r = isqrt(x)
    return r * r == x


def residue_density(N):
    """Analytic fraction of sum residues surviving the QR sieve: product over
    small primes l of (l + legendre(N,l)) / (2l). No enumeration."""
    d = 1.0
    for l in SMALL_PRIMES:
        if N % l == 0:
            continue
        d *= (l + legendre(N, l)) / (2 * l)
    return d


ENUM_CAP = 20000   # even candidates we are willing to brute-enumerate


def score(N, p, q, window):
    """Score the residue+congruence locator over a window [lo,hi] of sums S.

    `window` is known to contain S_true. We compute the residue density
    analytically (the real cost governor), and enumerate to measure isolation
    only when the window is within ENUM_CAP; otherwise we report that the
    window exceeds the cap (the honest large-window limitation) and the
    expected survivor count = window * density.
    """
    S_true = p + q
    lo, hi = window
    lo += lo % 2
    hi -= hi % 2
    n_even = (hi - lo) // 2 + 1
    density = residue_density(N)
    out = {
        "N_bits": N.bit_length(), "gap_bits": (p - q).bit_length(),
        "even_candidates": n_even,
        "residue_density": round(density, 6),
        "residue_shrink": round(1 / density, 1),
        "window_within_cap": n_even <= ENUM_CAP,
    }
    if n_even > ENUM_CAP:
        out["expected_residue_survivors"] = round(n_even * density, 1)
        out["note"] = "window exceeds enumeration cap; residue filter is constant-factor, so survivors scale with the window -- no cheap isolation here"
        return out
    t = perf_counter()
    after_res = [S for S in range(lo, hi + 1, 2) if residue_ok(S, N)]
    t_res = perf_counter() - t
    bases = (2, 3)
    tgt = [pow(a, N + 1, N) for a in bases]
    t = perf_counter()
    after_cong = [S for S in after_res
                  if all(pow(a, S, N) == g for a, g in zip(bases, tgt))]
    t_cong = perf_counter() - t
    survivors_sq = [S for S in after_cong if is_true_square(S * S - 4 * N)]
    out.update({
        "after_residue": len(after_res), "after_congruence": len(after_cong),
        "square_survivors": len(survivors_sq),
        "true_S_survives": S_true in survivors_sq,
        # residue sieve (cheap small-prime tests) removed this many expensive
        # congruence modexps, at the cost of one cheap test batch per candidate.
        "expensive_modexps_saved": n_even - len(after_res),
        "expensive_modexps_run": len(after_res),
        "pays_for_itself": (n_even - len(after_res)) > len(after_res),
        "residue_seconds": round(t_res, 5), "congruence_seconds": round(t_cong, 5),
    })
    return out


def run():
    rows = []
    # Fresh inputs across sizes and across balance (gap), each with an oracle
    # window sized to the true excess S - 2*sqrt(N) plus margin.
    for bits in (28, 36, 44):
        for gap_bits in (4, bits // 4, bits // 2 - 2):   # balanced-close -> skewed
            N, p, q = make_semiprime(bits, gap_bits)
            S = p + q
            base = 2 * (isqrt(N) + 1)
            excess = S - base
            margin = max(64, excess)                    # window definitely holds S
            rows.append(score(N, p, q, (base, S + margin)))
    return rows


if __name__ == "__main__":
    import json
    for r in run():
        print(json.dumps(r))
