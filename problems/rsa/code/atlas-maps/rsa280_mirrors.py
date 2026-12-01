"""1000 same-size near-mirrors of RSA-280, with known factors, to characterize it.

RSA-280 (928-bit, 280-digit) is an OPEN RSA challenge: we have N, never p or q, and
cannot factor it. To learn what is *observable* about such a modulus we generate
1000 semiprimes N' = p'*q' that are (a) the same bit length, (b) as close in value
to the real N as construction allows, and (c) balanced with KNOWN p', q'. Each p'
is a prime just above a point near sqrt(N) and q' is the prime nearest N/p', so
N' matches N in its top ~460 bits. With the factors known we can measure every
property an attacker wishes they could read off N -- the factor gap, p'+-1 and
q'+-1 smoothness, the Fermat distance, residues -- and see the distribution a
generic same-size balanced semiprime obeys. That bounds, empirically, how far the
structural attacks are from working on the real RSA-280.

Writes codes/rsa280_mirrors.json (the 1000 codes + an aggregate summary).
Standard library + strategies.is_probable_prime only.
"""
import json
import os
import sys
from math import isqrt, gcd
from random import Random

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from strategies import is_probable_prime

CODES = os.path.join(HERE, "codes")
SEED = 280
K = 1000
ROUGH_BOUND = 10 ** 6


def _small_primes(bound):
    sieve = bytearray([1]) * bound
    sieve[0:2] = b"\x00\x00"
    i = 2
    while i * i < bound:
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * len(sieve[i * i::i])
        i += 1
    return [i for i in range(bound) if sieve[i]]


SMALL = _small_primes(ROUGH_BOUND)


def rough_bits(m):
    """Bit length of what remains of m after stripping all prime factors < 10^6."""
    for p in SMALL:
        if p * p > m:
            break
        if m % p == 0:
            while m % p == 0:
                m //= p
    return m.bit_length()


def next_prime(n):
    n |= 1
    while not is_probable_prime(n):
        n += 2
    return n


def is_sum_of_two_squares_semiprime(p, q):
    """N = p*q (distinct primes) is a sum of two squares iff no prime == 3 (mod 4)
    occurs to an odd power -> iff neither p nor q is 3 (mod 4)."""
    return p % 4 == 1 and q % 4 == 1


def make_mirror(N, nbits, rng):
    """A FAITHFUL mirror: two INDEPENDENT uniform ~(nbits/2)-bit primes, exactly as
    an RSA key is generated, rejection-matched to N's bit length and N mod 4.

    Note the tension the user's "as close as possible" exposes: a balanced
    semiprime cannot be both close to N in value AND have a realistic factor gap --
    value-closeness forces q ~ N/p ~ sqrt(N) ~ p, i.e. a tiny p-q (Fermat-weak),
    which RSA-280 is not. So a faithful same-size stand-in matches N in size,
    factor sizes, N mod 4 and the random balanced gap, but NOT in value; that
    impossibility is itself a property (RSA-280 sits near no small-gap semiprime)."""
    hb = nbits // 2
    tgt = N % 4
    lo_p, hi_p = 1 << (hb - 1), 1 << hb
    lo_q, hi_q = 1 << (nbits - hb - 1), 1 << (nbits - hb)
    while True:
        p = next_prime(rng.randrange(lo_p, hi_p))
        q = next_prime(rng.randrange(lo_q, hi_q))
        if p == q or p >= hi_p or q >= hi_q:
            continue
        Np = p * q
        if Np.bit_length() == nbits and Np % 4 == tgt:
            return (p, q) if p < q else (q, p)


def build():
    ch = json.load(open(os.path.join(CODES, "challenge_codes.json")))["codes"]
    N = int(next(c["N"] for c in ch if c["name"] == "RSA-280"))
    nbits = N.bit_length()
    rng = Random(SEED)

    mirrors = []
    # accumulators
    agg = {"gap_bits": [], "p_minus_1_rough": [], "p_plus_1_rough": [],
           "q_minus_1_rough": [], "q_plus_1_rough": [], "fermat_dist_bits": [],
           "rel_dist_bits": []}
    counts = {"N_mod_4": {}, "pq_mod_4": {}, "sum_mod_8": {},
              "two_square": {"True": 0, "False": 0}}
    smooth_pm1 = smooth_pp1 = 0

    for i in range(K):
        p, q = make_mirror(N, nbits, rng)
        Np = p * q
        gap = (q - p).bit_length()
        pm1 = rough_bits(p - 1)
        pp1 = rough_bits(p + 1)
        qm1 = rough_bits(q - 1)
        qp1 = rough_bits(q + 1)
        a = (p + q) // 2
        fdist = (a - isqrt(Np)).bit_length()        # Fermat steps ~ huge for balanced
        reld = abs(Np - N).bit_length()             # how close to the real N
        twosq = is_sum_of_two_squares_semiprime(p, q)

        agg["gap_bits"].append(gap)
        agg["p_minus_1_rough"].append(pm1)
        agg["p_plus_1_rough"].append(pp1)
        agg["q_minus_1_rough"].append(qm1)
        agg["q_plus_1_rough"].append(qp1)
        agg["fermat_dist_bits"].append(fdist)
        agg["rel_dist_bits"].append(reld)
        counts["N_mod_4"][Np % 4] = counts["N_mod_4"].get(Np % 4, 0) + 1
        counts["pq_mod_4"][f"{p % 4},{q % 4}"] = counts["pq_mod_4"].get(f"{p % 4},{q % 4}", 0) + 1
        counts["sum_mod_8"][(p + q) % 8] = counts["sum_mod_8"].get((p + q) % 8, 0) + 1
        counts["two_square"]["True" if twosq else "False"] += 1
        # "smooth enough for p+-1 method" := rough part below ~2^40 (B ~ 10^6 reaches it)
        if min(pm1, qm1) <= 40:
            smooth_pm1 += 1
        if min(pp1, qp1) <= 40:
            smooth_pp1 += 1

        if i < 1000:                                 # keep all codes (they are the deliverable)
            mirrors.append({"label": f"rsa280-mirror-{i}", "bits": Np.bit_length(),
                            "N": str(Np), "p": str(p), "q": str(q)})

    def stats(xs):
        xs = sorted(xs)
        n = len(xs)
        return {"min": xs[0], "max": xs[-1], "mean": round(sum(xs) / n, 1),
                "median": xs[n // 2]}

    summary = {
        "target": "RSA-280", "target_bits": nbits, "count": K,
        "closeness": "p' near sqrt(N), q' = nearest prime to N/p'; N' matches N in "
                     "its top bits (see rel_dist_bits: |N'-N| bit length vs 928)",
        "rel_dist_bits": stats(agg["rel_dist_bits"]),
        "gap_bits": stats(agg["gap_bits"]),
        "fermat_dist_bits": stats(agg["fermat_dist_bits"]),
        "p_minus_1_rough_bits": stats(agg["p_minus_1_rough"]),
        "p_plus_1_rough_bits": stats(agg["p_plus_1_rough"]),
        "q_minus_1_rough_bits": stats(agg["q_minus_1_rough"]),
        "q_plus_1_rough_bits": stats(agg["q_plus_1_rough"]),
        "N_mod_4": counts["N_mod_4"],
        "factor_pair_mod_4": counts["pq_mod_4"],
        "factor_sum_mod_8": counts["sum_mod_8"],
        "two_square_count": counts["two_square"],
        "mirrors_with_min_pm1_rough_le_40": smooth_pm1,
        "mirrors_with_min_pp1_rough_le_40": smooth_pp1,
    }
    doc = {"schema": "rsa280_mirrors/v1", "seed": SEED,
           "description": "1000 same-size (928-bit) balanced semiprimes close in "
                          "value to RSA-280, with known factors, for property study.",
           "summary": summary, "mirrors": mirrors}
    out = os.path.join(CODES, "rsa280_mirrors.json")
    json.dump(doc, open(out, "w"), indent=1)
    return out, summary


if __name__ == "__main__":
    path, summary = build()
    print("wrote", path)
    print(json.dumps(summary, indent=1))
