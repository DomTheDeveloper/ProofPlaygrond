"""One RSA-shaped semiprime per core solver technique, each isolated and verified.

For every factoring technique the portfolio exposes, this builds a single crafted
modulus that the technique defeats, runs factor_integer with *only that stage
enabled*, and checks that the stage alone returns the planted factors with the
expected method name. It then confirms the default and strong portfolios solve it
too, and that the weak indicator fires (or, for the ECM-only target, stays clean).

The crafted moduli are reproducible demonstrators, not the official RSA Factoring
Challenge numbers (see challenges.txt). Run with --emit to (re)write techniques.txt,
-v for detail. Exit status is nonzero on any failure. Standard library only.
"""
from __future__ import annotations

import argparse
import os
import random
import sys

import factor_portfolio as fp
from factor_portfolio import DEFAULT_OPTIONS, factor_integer, is_probable_prime

HERE = os.path.dirname(os.path.abspath(__file__))
TECHNIQUES = os.path.join(HERE, "techniques.txt")
SEED = 20261201


def rp(bits, rng):
    while True:
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if is_probable_prime(x):
            return x


def near_prime(p, rng):
    d = p
    while True:
        d += 2
        if is_probable_prime(d):
            return d


def _jacobi(a, m):
    a %= m
    r = 1
    while a:
        while not a & 1:
            a >>= 1
            if m & 7 in (3, 5):
                r = -r
        a, m = m, a
        if a & 3 == 3 and m & 3 == 3:
            r = -r
        a %= m
    return r if m == 1 else 0


def _powersmooth(bound, bits, rng):
    """A product of DISTINCT primes <= bound of about `bits` bits (so every prime
    power dividing it is <= bound: genuinely power-smooth, what p +/- 1 methods need)."""
    pool = [p for p, _ in fp._prime_power_plan(bound)]
    rng.shuffle(pool)
    m = 1
    for p in pool:
        if m.bit_length() >= bits:
            break
        m *= p
    return m


def smooth_prime(bound, bits, rng, plus=False, seeds=()):
    """A prime with p-1 (or p+1) power-smooth to `bound`. For p+1, optionally require
    that one of `seeds` has (seed^2-4 | p) = -1 so the Williams rank divides p+1."""
    for _ in range(4000):
        m = _powersmooth(bound, bits, rng)
        if m.bit_length() < bits:
            continue
        cand = m - 1 if plus else m + 1
        if is_probable_prime(cand) and (not seeds or any(_jacobi(s * s - 4, cand) == -1 for s in seeds)):
            return cand
    raise RuntimeError("no smooth prime; raise bound")


def stage2_prime(b1, b2, bits, rng, plus=False):
    """p-1 (or p+1) = (power-smooth to b1) * (one prime in (b1, b2])."""
    mids = list(fp._primes_in(b1, b2))
    for _ in range(4000):
        m = rng.choice(mids) * _powersmooth(b1, bits - 16, rng)
        cand = m - 1 if plus else m + 1
        if cand.bit_length() >= bits - 2 and is_probable_prime(cand):
            return cand
    raise RuntimeError("no stage-2 prime; widen bounds")


def nonsmooth_prime(bits, rng, bound=1_000_000):
    def rough(x):
        _, co = _strip(x, bound)
        return co > bound
    for _ in range(100_000):
        p = rp(bits, rng)
        if rough(p - 1) and rough(p + 1):
            return p
    raise RuntimeError("no non-smooth prime")


def _strip(x, bound):
    for p in fp._prime_sieve_list(bound):
        if p * p > x:
            break
        while x % p == 0:
            x //= p
    return None, x


def only(**enabled):
    """Options with every stage disabled except those named (keeps named values)."""
    opts = {k: 0 for k in DEFAULT_OPTIONS}
    opts.update(enabled)
    return opts


def build_suite(seed=SEED):
    rng = random.Random(seed)
    S = []

    def add(technique, N, p, q, method, options, shape, in_default, weak_detectable):
        S.append({"technique": technique, "N": int(N), "p": int(min(p, q)), "q": int(max(p, q)),
                  "method": method, "options": options, "shape": shape,
                  "in_default": in_default, "weak_detectable": weak_detectable})

    # trial division: the portfolio's always-on small-prime net reaches 199.
    p = rp_in(149, 199, rng); q = rp(120, rng)
    add("small_divisor", p * q, p, q, "small_divisor", only(),
        f"{p} (<=199) * 120-bit prime", True, True)

    # perfect square (always-on)
    p = rp(80, rng)
    add("perfect_square", p * p, p, p, "perfect_square", only(),
        "p^2, a repeated prime (degenerate key)", True, True)

    # Fermat prefix (close factors)
    p = rp(100, rng); q = near_prime(p, rng)
    add("fermat_prefix", p * q, p, q, "fermat_prefix", only(fermat_steps=64),
        "two ~100-bit primes a few apart", True, True)

    # progression (atlas equal-bit sieve) -- balanced, moderate size
    p = rp(26, rng); q = rp(26, rng)
    add("progression", p * q, p, q, "progression",
        only(progression_blocks=256, progression_squares=64),
        "balanced ~52-bit product (atlas progression sieve)", True, True)

    # missing-sum (atlas bounded sum search) -- small balanced
    p = rp(20, rng); q = rp(20, rng)
    add("missing_sum", p * q, p, q, "missing_sum",
        only(sum_blocks=256, sum_candidates=4096),
        "balanced ~40-bit product (bounded missing-sum search)", True, True)

    # Pollard p-1 (1000-smooth p-1 so the default bound=1000 also catches it)
    p = smooth_prime(1000, 80, rng, plus=False); q = rp(80, rng)
    add("pollard_pminus1", p * q, p, q, "pollard_pminus1", only(pminus1_bound=2000),
        "p-1 is 1000-smooth, p ~80 bits * 80-bit prime", True, True)

    # Pollard p-1 stage two: p-1 = 1000-smooth * one prime in (1000, 40000].
    # Not in the default (no stage two there); the weak scan's bound=50000 catches it.
    p = stage2_prime(1000, 40000, 100, rng, plus=False); q = rp(100, rng)
    add("pollard_pminus1_stage2", p * q, p, q, "pollard_pminus1_stage2",
        only(pminus1_bound=1000, pminus1_b2=100000),
        "p-1 = 1000-smooth * one prime in (1000, 40000], p ~100 bits", False, True)

    # Williams p+1 (p+1 2000-smooth, a default seed works). Not in the default.
    p = smooth_prime(2000, 100, rng, plus=True, seeds=(5, 8)); q = rp(100, rng)
    add("williams_pplus1", p * q, p, q, "williams_pplus1", only(pplus1_bound=5000),
        "p+1 is 2000-smooth, p ~100 bits * 100-bit prime", False, True)

    # Brent rho (a small-medium factor the cheap scan still catches)
    p = rp(34, rng); q = rp(150, rng)
    add("brent_rho", p * q, p, q, "brent_rho", only(rho_steps=1 << 22, rho_restarts=6),
        "34-bit prime * 150-bit prime (a factor far below sqrt N)", True, True)

    # Lenstra ECM (medium factor, p-1 and p+1 both rough so only ECM's varying curve
    # orders split it -- rho and p+-1 miss). A medium factor is itself a weakness.
    p = nonsmooth_prime(44, rng); q = rp(160, rng)
    add("lenstra_ecm", p * q, p, q, "lenstra_ecm", only(ecm_curves=300, ecm_b1=11000, ecm_b2=1000000),
        "44-bit prime (p-1, p+1 rough) * 160-bit prime (ECM niche)", True, True)

    return S


def rp_in(lo, hi, rng):
    cand = [x for x in range(lo, hi + 1) if is_probable_prime(x)]
    return rng.choice(cand)


def check_atlas_minus3(verbose):
    from geniustree import solve
    p, q = 1000003, 1000033
    prof = solve(p * q, minus3_blocks=None, factor_search=False)
    pair = prof["minus3"].get("factor_pair")
    ok = pair is not None and set(pair) == {p, q}
    print(("PASS" if ok else "FAIL"), "atlas minus3 (Eisenstein) factor_pair",
          f"-> {pair}" if verbose else "")
    return ok


def emit(suite, path=TECHNIQUES):
    lines = [
        "# One RSA-shaped semiprime per core solver technique (CRAFTED demonstrators).",
        "# Each modulus is a deliberately weak key solved by exactly one portfolio stage",
        "# when that stage is isolated. Reproducible; NOT the official RSA challenges",
        f"# (see challenges.txt). Regenerate: python check_factor_techniques.py --emit (seed={SEED}).",
        "#",
        "# Tab-separated: technique  method  bits  shape  N  p  q",
        "",
    ]
    for r in suite:
        lines.append("\t".join([r["technique"], r["method"], str(r["N"].bit_length()),
                                r["shape"], str(r["N"]), str(r["p"]), str(r["q"])]))
    open(path, "w").write("\n".join(lines) + "\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--emit", action="store_true", help="rewrite techniques.txt")
    ap.add_argument("-v", "--verbose", action="store_true")
    ap.add_argument("--seed", type=int, default=SEED)
    args = ap.parse_args()
    fails = []

    def check(name, cond, info=""):
        print(("PASS" if cond else "FAIL"), name, info if args.verbose else "")
        if not cond:
            fails.append(name)

    print("== one RSA per technique (isolated stage) ==")
    suite = build_suite(args.seed)
    for r in suite:
        N, tech = r["N"], r["technique"]
        want = {r["p"], r["q"]}
        # (a) isolated stage solves with the expected method
        iso = factor_integer(N, options=r["options"])
        iso_ok = iso["status"] == "factored" and set(iso["factors"]) == want and iso["method"] == r["method"]
        check(f"[{tech}] isolated stage -> {r['method']}", iso_ok,
              f"N={N} ({N.bit_length()}b) got method={iso['method']} factors={iso['factors']}")
        # (b) the right portfolio tier solves it: default if the stage is on there,
        #     otherwise the strong preset (which enables every stage).
        if r["in_default"]:
            res = factor_integer(N)
            check(f"[{tech}] default portfolio solves", res["status"] == "factored" and set(res["factors"]) == want,
                  f"method={res['method']}")
        else:
            # Enable just this stage on top of the default portfolio (precise and fast).
            enabled = dict(DEFAULT_OPTIONS)
            enabled.update({k: v for k, v in r["options"].items() if v})
            res = factor_integer(N, options=enabled)
            check(f"[{tech}] default+stage solves (stage not in default)",
                  res["status"] == "factored" and set(res["factors"]) == want, f"method={res['method']}")
        # (c) weak scan matches expectation
        scan = fp.weakness_scan(N)
        check(f"[{tech}] weak scan {'fires' if r['weak_detectable'] else 'stays clean (strong-only)'}",
              scan["appears_weak"] == r["weak_detectable"],
              f"appears_weak={scan['appears_weak']} flags={[f['weakness'] for f in scan['findings']]}")

    print("\n== atlas norm-form technique (through solve) ==")
    if not check_atlas_minus3(args.verbose):
        fails.append("atlas minus3")

    print("\n== secure-modulus control ==")
    rng = random.Random(args.seed + 1)
    secure = fp.weakness_scan(rp(96, rng) * rp(96, rng))
    check("secure 192-bit modulus: weak scan clean", not secure["appears_weak"],
          f"findings={secure['findings']}")

    if args.emit:
        emit(suite)
        print(f"\nwrote {TECHNIQUES}")
    print(f"\nTOTAL FAILS: {len(fails)} {fails}")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
