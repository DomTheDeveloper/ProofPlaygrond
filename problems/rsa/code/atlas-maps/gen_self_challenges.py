"""Generate a reproducible, verified self-challenge suite: codes/self_challenges.json.

Two sections, so the contrast is explicit:

  * STANDARD -- "perfectly done" RSA: N = p*q with two independent random primes
    of equal bit length. No exploitable structure. A ladder from very low up to
    4096 bits. These are the security assumption; only the small end is within
    reach of a pure-Python toolkit (see the benchmarked ceiling), and that is the
    point -- the large ones are listed to mark the wall, not because we crack them.

  * NON-STANDARD -- the same N = p*q, but with one planted weakness each. These
    crack at ANY size, 4096 bits included, because a single structural method
    (Fermat, rho, p-1, Lehman) short-circuits the search. Real RSA key generation
    exists precisely to avoid every one of these.

Every entry is verified: p and q prime (the repo's Baillie-PSW-grade test), p*q
== N, p != q, and the recomputed bit length. Seeded (`SEED`) for reproducibility.

Honest note: the weaknesses here are classic, well known, and each defeated by a
single textbook method. Cracking a *non-standard* 4096-bit modulus says nothing
about cracking a *standard* one; it only demonstrates that structure, not size,
is what a general factorer exploits.
"""
import json
import sys
from random import Random

sys.path.insert(0, "/home/user/math/problems/rsa/code/atlas-maps")
from strategies import is_probable_prime

SEED = 20261201
OUT = "codes/self_challenges.json"


def rand_prime(bits, rng):
    if bits < 2:
        return 2 if bits == 1 else 2
    while True:
        n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if is_probable_prime(n):
            return n


def next_prime(n):
    n |= 1
    while not is_probable_prime(n):
        n += 2
    return n


def primes_below(B):
    sieve = bytearray([1]) * B
    sieve[0:2] = b"\x00\x00"
    i = 2
    while i * i < B:
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * len(sieve[i * i::i])
        i += 1
    return [i for i in range(B) if sieve[i]]


# ----- STANDARD: balanced random RSA ----------------------------------------
def gen_standard(bits, rng):
    hb = bits // 2
    p = rand_prime(hb, rng)
    q = rand_prime(bits - hb, rng)
    while q == p:
        q = rand_prime(bits - hb, rng)
    if p > q:
        p, q = q, p
    return p, q


# ----- NON-STANDARD families -------------------------------------------------
def gen_fermat_close(bits, rng):
    """|p - q| tiny: Fermat's method finds (p+q)/2 in a handful of steps at any
    size (a - ceil(sqrt N) ~ (p-q)^2 / (8 sqrt N) -> O(1) for a small gap)."""
    hb = bits // 2
    p = rand_prime(hb, rng)
    gap = rng.randrange(2, 1 << 20)
    q = next_prime(p + gap)
    if p > q:
        p, q = q, p
    return p, q


def gen_small_factor(bits, rng, small_bits=24):
    """One ~24-bit prime factor (above the 2^16 trial bound, so rho catches it):
    Pollard rho finds a d-bit factor in ~2^(d/2) steps, independent of N."""
    sp = rand_prime(small_bits, rng)
    lp = rand_prime(bits - small_bits, rng)
    while lp == sp:
        lp = rand_prime(bits - small_bits, rng)
    p, q = (sp, lp) if sp < lp else (lp, sp)
    return p, q


def gen_smooth_pm1(bits, rng, B=5000):
    """p - 1 is B-smooth and squarefree: Pollard p-1 recovers p once stage-1 bound
    >= B, independent of N's size. q is an ordinary random prime."""
    sp = [x for x in primes_below(B) if x > 2]
    hb = bits // 2
    while True:
        m = 2
        used = set()
        while m.bit_length() < hb - 1:
            x = rng.choice(sp)
            if x in used:
                continue
            used.add(x)
            m *= x
        p = m + 1
        if p.bit_length() == hb and is_probable_prime(p):
            break
    q = rand_prime(bits - hb, rng)
    while q == p:
        q = rand_prime(bits - hb, rng)
    p, q = (p, q) if p < q else (q, p)
    return p, q


def gen_smooth_pp1(bits, rng, B=5000):
    """p + 1 is B-smooth and squarefree: Williams p+1 recovers p once the stage-1
    bound >= B, independent of N's size. q is an ordinary random prime."""
    sp = [x for x in primes_below(B) if x > 2]
    hb = bits // 2
    while True:
        m = 2
        used = set()
        while m.bit_length() < hb - 1:
            x = rng.choice(sp)
            if x in used:
                continue
            used.add(x)
            m *= x
        p = m - 1                             # p + 1 = m is B-smooth
        if p.bit_length() == hb and is_probable_prime(p):
            break
    q = rand_prime(bits - hb, rng)
    while q == p:
        q = rand_prime(bits - hb, rng)
    p, q = (p, q) if p < q else (q, p)
    return p, q


def gen_lehman_ratio(bits, rng):
    """q ~ k*p for a small integer k: the factors sit at a near-rational ratio, so
    Lehman's method (and Hart's one-line) land on the split quickly."""
    k = rng.choice((2, 3, 5))
    hb = bits // 2
    # p ~ hb-ish so that k*p ~ (bits-hb) bits; pick p so that p*q ~ bits
    pbits = (bits - 1) // 2 - (k.bit_length() - 1) // 1
    pbits = max(8, pbits)
    p = rand_prime(pbits, rng)
    q = next_prime(k * p + rng.randrange(2, 1 << 10))
    while q == p:
        q = next_prime(q + 2)
    p, q = (p, q) if p < q else (q, p)
    return p, q


def gen_fermat_near_square(bits, rng):
    """N = p*q with p, q CONSECUTIVE primes, so N sits within the first Fermat step
    of a perfect square: a = ceil(sqrt N) and a^2 - N = ((q-p)/2)^2 is a square at
    step 0. The extreme close-prime case -- one Fermat step at any size."""
    hb = bits // 2
    p = rand_prime(hb, rng)
    q = next_prime(p + 2)
    p, q = (p, q) if p < q else (q, p)
    return p, q


def gen_ecm_smooth_order(bits, rng, mbits=48):
    """One medium (~48-bit) prime factor: above Pollard rho's budget but caught by
    ECM, which succeeds once a curve's group order over F_p is smooth. The large
    cofactor makes N any size; ECM finds the medium factor regardless."""
    mp = rand_prime(mbits, rng)
    lp = rand_prime(bits - mbits, rng)
    while lp == mp:
        lp = rand_prime(bits - mbits, rng)
    p, q = (mp, lp) if mp < lp else (lp, mp)
    return p, q


def verify(p, q):
    assert is_probable_prime(p) and is_probable_prime(q) and p != q
    return p * q


def entry(label, family, technique, p, q):
    N = verify(p, q)
    return {"label": label, "family": family, "target_technique": technique,
            "bits": N.bit_length(), "N": str(N), "p": str(p), "q": str(q)}


def build():
    rng = Random(SEED)
    std_bits = [8, 16, 24, 32, 48, 64, 80, 96, 112, 128, 160, 192, 256, 384,
                512, 768, 1024, 1536, 2048, 3072, 4096, 8192]
    standard = []
    for b in std_bits:
        p, q = gen_standard(b, rng)
        standard.append(entry(f"std-{b}b", "balanced", "wall (SIQS/NFS)", p, q))

    nonstd = []
    for b in (128, 256, 512, 1024, 2048, 4096, 8192):
        p, q = gen_fermat_close(b, rng)
        nonstd.append(entry(f"fermat-close-{b}b", "fermat_close", "fermat", p, q))
    for b in (128, 256, 512, 1024, 2048, 4096, 8192):
        p, q = gen_small_factor(b, rng)
        nonstd.append(entry(f"small-factor-{b}b", "small_factor", "rho", p, q))
    for b in (128, 256, 512, 1024):
        p, q = gen_smooth_pm1(b, rng)
        nonstd.append(entry(f"smooth-pm1-{b}b", "smooth_p_minus_1", "pm1", p, q))
    for b in (128, 256, 512, 1024):
        p, q = gen_smooth_pp1(b, rng)
        nonstd.append(entry(f"smooth-pp1-{b}b", "smooth_p_plus_1", "pp1", p, q))
    for b in (96, 128, 160, 256, 512):
        p, q = gen_lehman_ratio(b, rng)
        nonstd.append(entry(f"lehman-ratio-{b}b", "lehman_ratio", "lehman/hart", p, q))
    for b in (128, 256, 512, 1024, 2048, 4096, 8192):
        p, q = gen_fermat_near_square(b, rng)
        nonstd.append(entry(f"fermat-near-square-{b}b", "fermat_near_square", "fermat", p, q))
    for b in (160, 192, 224):
        p, q = gen_ecm_smooth_order(b, rng)
        nonstd.append(entry(f"ecm-smooth-order-{b}b", "ecm_smooth_order", "ecm", p, q))

    doc = {
        "schema": "self_challenges/v1",
        "seed": SEED,
        "description": "Self-generated factoring challenges. STANDARD = perfectly "
                       "done balanced RSA (hard; small end only). NON-STANDARD = one "
                       "planted structural weakness each (crackable at any size).",
        "verification": "p,q prime (Baillie-PSW-grade); p*q==N; p!=q; bits recomputed",
        "standard": standard,
        "nonstandard": nonstd,
    }
    return doc


if __name__ == "__main__":
    doc = build()
    with open(OUT, "w") as f:
        json.dump(doc, f, indent=1)
    print(f"wrote {OUT}: {len(doc['standard'])} standard, "
          f"{len(doc['nonstandard'])} non-standard")
    print("standard bits:", [c["bits"] for c in doc["standard"]])
    from collections import Counter
    print("non-standard families:", dict(Counter(c["family"] for c in doc["nonstandard"])))
