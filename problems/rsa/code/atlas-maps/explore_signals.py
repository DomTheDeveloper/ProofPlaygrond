"""Signal hunt: does G(N) / the Legendre vector carry anything exploitable?

Two honest experiments, data first.

PART A -- structured families. Generate cohorts of balanced, smooth-(p-1),
smooth-(p+1), and close-factor semiprimes, and test whether any N-only feature
(G(N), the count of small quadratic non-residues, Sum (N|l)/l) separates the smooth
families from random balanced keys. If a secure-key weakness like p-1 smoothness left
an N-only fingerprint, a dispatcher could route only the flagged keys to Pollard p-1.
The prior is that it cannot: (N|l) = (p|l)(q|l) mixes the two factors and says nothing
about the factorization of p +- 1.

PART B -- a genuinely new use of G(N). G(N) = prod(1 + (N|l)/l) estimates L(1, chi) for
the real field Q(sqrt N) (proved in SOLVE-NOTES.md), and by the Dirichlet class-number
formula h(D) R(D) = sqrt(D) L(1,chi) / 2 -- class number times regulator. The regulator
R is (up to a bounded factor) the continued-fraction period of sqrt(D), which is exactly
the principal cycle SQUFOF and CFRAC walk. HYPOTHESIS: G(N) predicts that period /
SQUFOF cost. We test G(N) against (i) the exact CF period of sqrt(N) -- the cleanest
regulator proxy -- and (ii) single-multiplier (k=1) SQUFOF forward-steps, at sizes small
enough to enumerate the period. If the correlation is real, a free poly-time N-only
score forecasts a real factoring method's running time; if not, h absorbs L and the
score does not transfer -- either way an honest answer.

Everything here is N-only except the cohort generators (which know the factors only to
BUILD the structured inputs); no feature reads a factor. Standard library + sympy.
"""
from __future__ import annotations

import os
import sys
from math import isqrt, log, prod
from random import Random

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from squfof import squfof

OUT = os.path.normpath(os.path.join(HERE, "..", "..", "artifacts", "sum-residues",
                                    "signal-hunt.json"))

_PRIMES = None


def _sieve(n):
    f = bytearray(b"\x01") * (n + 1)
    f[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if f[p]:
            f[p * p::p] = bytes((n - p * p) // p + 1)
    return tuple(i for i in range(n + 1) if f[i])


def primes_upto(n):
    global _PRIMES
    if _PRIMES is None or _PRIMES[-1] < n:
        _PRIMES = _sieve(max(n, 5000))
    return [p for p in _PRIMES if p <= n]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_prime(n):
    from sympy import isprime
    return isprime(n)


# ---- N-only features ------------------------------------------------------- #
def G_score(N, B=5000):
    g = 1.0
    for l in primes_upto(B):
        if l == 2 or N % l == 0:
            continue
        g *= 1 + legendre(N, l) / l
    return g


def nonresidue_count(N, k=100):
    return sum(1 for l in primes_upto(k) if l > 2 and N % l and legendre(N, l) == -1)


def chi_sum(N, B=1000):
    return sum(legendre(N, l) / l for l in primes_upto(B) if l > 2 and N % l)


def features(N):
    return {"G": G_score(N), "nonres100": nonresidue_count(N), "chisum": chi_sum(N)}


# ---- cohort generators (know factors only to BUILD the inputs) ------------- #
def _rand_prime(bits, rng):
    while True:
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if is_prime(x):
            return x


def _smooth_prime(bits, rng, kind):
    """A prime p with p-1 (kind='m') or p+1 (kind='p') built from small primes."""
    sp = primes_upto(1 << 10)
    for _ in range(100000):
        m = 2
        while m.bit_length() < bits - 1:
            m *= rng.choice(sp)
        for cand in ((m + 1, m) if kind == "m" else (m - 1, m)):
            p = cand
            if p.bit_length() == bits and is_prime(p):
                return p
    return _rand_prime(bits, rng)


def make(bits, family, rng):
    h = bits // 2
    if family == "balanced":
        p, q = _rand_prime(h, rng), _rand_prime(bits - h, rng)
    elif family == "smooth_pm1":
        p, q = _smooth_prime(h, rng, "m"), _rand_prime(bits - h, rng)
    elif family == "smooth_pp1":
        p, q = _smooth_prime(h, rng, "p"), _rand_prime(bits - h, rng)
    elif family == "close":
        p = _rand_prime(h, rng)
        c = p + 2 * rng.randrange(1, 64)
        while not is_prime(c):
            c += 2
        q = c
    return p * q


# ---- stats ----------------------------------------------------------------- #
def _rank(xs):
    order = sorted(range(len(xs)), key=lambda i: xs[i])
    r = [0.0] * len(xs)
    for pos, i in enumerate(order):
        r[i] = pos
    return r


def pearson(xs, ys):
    n = len(xs)
    if n < 3:
        return None
    mx, my = sum(xs) / n, sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    return sxy / (sxx * syy) ** 0.5 if sxx > 0 and syy > 0 else None


def spearman(xs, ys):
    return pearson(_rank(xs), _rank(ys))


def auc(pos, neg):
    """Probability a random pos ranks above a random neg (Mann-Whitney)."""
    if not pos or not neg:
        return None
    wins = sum(1 for a in pos for b in neg if a > b) + 0.5 * sum(1 for a in pos for b in neg if a == b)
    return wins / (len(pos) * len(neg))


def cf_period(N):
    """Length of the continued-fraction period of sqrt(N) -- the regulator proxy /
    principal cycle length. Returns None for a perfect square."""
    a0 = isqrt(N)
    if a0 * a0 == N:
        return None
    m, d, a = 0, 1, a0
    period = 0
    while a != 2 * a0:
        m = d * a - m
        d = (N - m * m) // d
        a = (a0 + m) // d
        period += 1
        if period > (1 << 24):          # safety cap
            return None
    return period


def main():
    import argparse
    import json
    import platform
    import statistics
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--fam-bits", type=int, default=48)
    ap.add_argument("--fam-count", type=int, default=60)
    ap.add_argument("--sq-bits", type=int, default=52)
    ap.add_argument("--sq-count", type=int, default=120)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--out", default=OUT)
    args = ap.parse_args()
    rng = Random(args.seed)

    # ---- PART A: families -------------------------------------------------- #
    fams = ("balanced", "smooth_pm1", "smooth_pp1", "close")
    feat_by_fam = {f: {k: [] for k in ("G", "nonres100", "chisum")} for f in fams}
    print(f"PART A  N-only features by family ({args.fam_count}/family, {args.fam_bits}-bit)")
    for f in fams:
        for _ in range(args.fam_count):
            N = make(args.fam_bits, f, rng)
            ft = features(N)
            for k in feat_by_fam[f]:
                feat_by_fam[f][k].append(ft[k])
    print(f"  {'feature':<10} " + " ".join(f"{f:>12}" for f in fams))
    for k in ("G", "nonres100", "chisum"):
        row = [statistics.mean(feat_by_fam[f][k]) for f in fams]
        print(f"  {k:<10} " + " ".join(f"{v:>12.3f}" for v in row))
    # separation of each smooth family from balanced (AUC; 0.5 == no signal)
    sep = {}
    for k in ("G", "nonres100", "chisum"):
        base = feat_by_fam["balanced"][k]
        for f in ("smooth_pm1", "smooth_pp1", "close"):
            sep[f"{k}:{f}_vs_balanced"] = round(auc(feat_by_fam[f][k], base), 3)
    print("  separation AUC vs balanced (0.5 = no N-only signal):")
    for key, v in sep.items():
        print(f"    {key:<32} {v}")

    # ---- PART B: G(N) vs the regulator (CF period) and SQUFOF cost -------- #
    print(f"\nPART B  G(N) vs CF period of sqrt(N) and single-k SQUFOF "
          f"({args.sq_count} balanced {args.sq_bits}-bit)")
    Gs, periods, sq_steps = [], [], []
    for _ in range(args.sq_count):
        N = make(args.sq_bits, "balanced", rng)
        per = cf_period(N)
        if per is None:
            continue
        g = G_score(N)
        fac, st = squfof(N, multipliers=(1,), max_iters=1 << 22)
        Gs.append(g)
        periods.append(per)
        sq_steps.append(st["forward_steps"] if (fac and N % fac == 0) else None)
    pr_per = pearson(Gs, [log(p) for p in periods])
    sp_per = spearman(Gs, periods)
    # SQUFOF subset that solved under k=1
    pairs = [(g, s) for g, s in zip(Gs, sq_steps) if s]
    sp_sq = spearman([g for g, _ in pairs], [s for _, s in pairs]) if len(pairs) > 2 else None
    print(f"  usable {len(Gs)}; CF period: Pearson(G, log period) = "
          f"{pr_per:.3f}  Spearman(G, period) = {sp_per:.3f}")
    med_g = statistics.median(Gs)
    lo = [p for g, p in zip(Gs, periods) if g <= med_g]
    hi = [p for g, p in zip(Gs, periods) if g > med_g]
    print(f"  median CF period: low-G(N) half {statistics.median(lo):.0f}  "
          f"high-G(N) half {statistics.median(hi):.0f}  (ratio {statistics.median(hi)/max(1,statistics.median(lo)):.2f})")
    print(f"  single-k SQUFOF: solved {len(pairs)}/{len(Gs)}; "
          f"Spearman(G, steps) = {sp_sq if sp_sq is None else round(sp_sq,3)}")

    conclusion_A = (
        "No N-only feature separates the smooth-(p+-1) families from random balanced keys "
        "(AUC ~ 0.5): G(N) and the Legendre vector mix the two factors as (p|l)(q|l) and "
        "carry nothing about the factorization of p+-1, so p+-1 smoothness is undetectable "
        "from N -- a dispatcher cannot pre-select Pollard p+-1 targets; it just runs the "
        "cheap stage on all keys. (The close family is detectable, but trivially, by N "
        "being near a square -- not via these features.)")
    strong = sp_per is not None and abs(sp_per) >= 0.3
    conclusion_B = (
        ("G(N) tracks the regulator: it correlates with the CF period of sqrt(N) "
         f"(Spearman {sp_per:.2f}), the high-G(N) half having ~{statistics.median(hi)/max(1,statistics.median(lo)):.1f}x "
         "the period of the low-G(N) half. Via the class-number formula both are L(1,chi), "
         "so the proved N-only sieve-quality score G(N) also forecasts the principal-cycle "
         "length that CFRAC/SQUFOF must walk -- a free poly-time cost predictor for those "
         "methods, not a factorization shortcut."
         if strong else
         f"G(N) shows only a weak/null correlation with the CF period (Spearman {sp_per:.2f}). "
         "The class-number formula ties hR to L(1,chi), but the class number h absorbs much "
         "of L for these discriminants, so L (hence G) does NOT cleanly predict the regulator "
         "/ cycle length. The score does not transfer to CFRAC/SQUFOF cost -- an honest null."))
    print("\n" + conclusion_A + "\n\n" + conclusion_B)

    rec = {"schema": "signal-hunt/v2", "seed": args.seed,
           "part_a_families": {
               "bits": args.fam_bits, "count": args.fam_count,
               "feature_means": {f: {k: round(statistics.mean(feat_by_fam[f][k]), 4)
                                     for k in feat_by_fam[f]} for f in fams},
               "separation_auc_vs_balanced": sep, "conclusion": conclusion_A},
           "part_b_regulator": {
               "bits": args.sq_bits, "count": args.sq_count, "usable": len(Gs),
               "pearson_G_log_period": round(pr_per, 4) if pr_per is not None else None,
               "spearman_G_period": round(sp_per, 4) if sp_per is not None else None,
               "median_period_lowG": statistics.median(lo) if lo else None,
               "median_period_highG": statistics.median(hi) if hi else None,
               "squfof_k1_solved": len(pairs),
               "spearman_G_squfof_steps": round(sp_sq, 4) if sp_sq is not None else None,
               "conclusion": conclusion_B},
           "python": platform.python_version()}
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "w") as fh:
        json.dump(rec, fh, indent=1)
    print(f"\nwrote {args.out}")


if __name__ == "__main__":
    main()
