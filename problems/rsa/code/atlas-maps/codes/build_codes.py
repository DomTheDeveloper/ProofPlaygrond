"""Generate the derived code files from challenge_codes.json.

Reads the canonical challenge_codes.json and writes:
  challenge_notes.json  public atlas observations per RSA number (verified extras when solved)
  mirror_codes.json     for each challenge, matched known-factor look-alikes (same bits, same N mod 4)
  mirror_notes.json     deep per-mirror notes (we know the factors, so these are exact)
  test_codes.json       a large bank of known-factor semiprimes for testing every technique
  test_notes.json       per-test-code property notes

Everything but challenge_codes.json is reproducible from a seed. Run:
  python build_codes.py            # regenerate all derived files
  python build_codes.py --seed S   # a different reproducible draw
Standard library only.
"""
from __future__ import annotations

import argparse
import json
import os
import random
from math import gcd, isqrt

import sys
HERE = os.path.dirname(os.path.abspath(__file__))
ATLAS = os.path.dirname(HERE)
sys.path.insert(0, ATLAS)

from factor_portfolio import is_probable_prime, factor_integer, DEFAULT_OPTIONS, STRONG_OPTIONS
from crossings import kronecker, _prime_pair, _two_squares
from residues import sum_residues

SEED = 20261201
SMOOTH_PROBE = 1_000_000          # bounded smoothness probe for p-1 / p+1


def small_primes(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = bytes((limit - p * p) // p + 1)
    return tuple(i for i in range(limit + 1) if flags[i])


_SP = small_primes(SMOOTH_PROBE)


def smooth_part(x, bound=SMOOTH_PROBE):
    """(largest prime-power-free smooth cofactor stripped, surviving rough part)."""
    rough = x
    for p in _SP:
        if p * p > rough:
            break
        while rough % p == 0:
            rough //= p
    return rough  # 1 or a prime > bound or a product of primes > bound


def rand_prime(bits, rng):
    while True:
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if is_probable_prime(x):
            return x


# --------------------------------------------------------------------------- #
# Public observations for a challenge (N only), with verified extras if solved.
# --------------------------------------------------------------------------- #

_WHEEL_PP = (16, 9, 5, 7, 11, 13)       # 2^4 * 3^2 * 5 * 7 * 11 * 13 = 720720


def _wheel_fraction(N):
    """From N only: the QR-wheel survivor fraction for Fermat midpoints m (those with
    m^2-N a square modulo the wheel), multiplicative over prime powers, plus the mod-144
    survivor count. Smaller fraction = fewer midpoints a Fermat search must square-test.
    constant-floors paper, Section 5 (local-image constraint)."""
    from fractions import Fraction
    frac = Fraction(1)
    for mm in _WHEEL_PP:
        sq = {x * x % mm for x in range(mm)}
        Nm = N % mm
        frac *= Fraction(sum((m * m - Nm) % mm in sq for m in range(mm)), mm)
    sq144 = {x * x % 144 for x in range(144)}
    c144 = sum((m * m - N) % 144 in sq144 for m in range(144))
    return c144, float(frac)


def observe(N, p=None, q=None):
    root = isqrt(N)
    p_min, p_max = root + 1, N // 3
    bal_upper = isqrt(2 * N)                      # q < p < 2q  =>  p < sqrt(2N)
    two_sq = _two_squares(N, (), 0 if N.bit_length() > 256 else 64)
    pair = _prime_pair(N, two_sq["value"], (), 0)
    note = {
        "parity": "odd" if N & 1 else "even",
        "N_mod_4": N % 4, "N_mod_8": N % 8, "N_mod_3": N % 3,
        "composite_certificate": N != 2 and pow(2, N - 1, N) != 1,
        "sawtooth": {
            "comment": "larger prime p lies in (floor(sqrt N), N/3]; balanced keys put p below sqrt(2N)",
            "p_min_bits": p_min.bit_length(), "p_max_bits": p_max.bit_length(),
            "balanced_p_upper_bits": bal_upper.bit_length(),
            "half_sum_min_bits": root.bit_length(),
        },
        "two_square_status": two_sq["value"],      # True / False / None (not decided within budget)
        "witnesses": {
            "base2_fermat_residue_is_one": pow(2, N - 1, N) == 1,
            "kronecker": {str(a): kronecker(a, N) for a in (-1, 2, 3, 5, -3)},
        },
    }
    c144, wfrac = _wheel_fraction(N)
    note["fermat_wheel"] = {
        "comment": "from N: fraction of Fermat midpoints surviving the QR wheel mod "
                   "720720 (smaller = more prunable); constant-floors Section 5",
        "survivors_mod_144": c144,
        "fraction_mod_720720": round(wfrac, 7),
        "square_test_reduction_x": round(1 / wfrac) if wfrac else None,
    }
    if pair is not None:
        note["factor_residue_pairs_mod_4"] = pair["factor_residue_pairs_mod_4"]
        note["possible_factor_sum_mod_8"] = pair["possible_sum_mod_8"]
        note["singled_out_sum_mod_8"] = len(pair["possible_sum_mod_8"]) == 1
    if p and q:
        p, q = int(p), int(q)
        s = p + q
        note["verified"] = {
            "p_bits": p.bit_length(), "q_bits": q.bit_length(),
            "gap_bits": (p - q).bit_length(), "balanced": abs(p.bit_length() - q.bit_length()) <= 1,
            "p_mod_4": p % 4, "q_mod_4": q % 4, "sum_mod_8": s % 8,
            "p_minus_1_rough_bits": smooth_part(p - 1).bit_length(),
            "p_plus_1_rough_bits": smooth_part(p + 1).bit_length(),
            "q_minus_1_rough_bits": smooth_part(q - 1).bit_length(),
            "note": "p-1/p+1 rough_bits is the surviving factor after stripping primes < 1e6; "
                    "large rough_bits means not smooth (p+-1 methods will not help)",
        }
    return note


# --------------------------------------------------------------------------- #
# Mirrors: matched known-factor look-alikes of each challenge.
# --------------------------------------------------------------------------- #

def make_mirror(bits, rng, match_n_mod4=None, balanced=True):
    """A semiprime of exactly `bits` bits with known factors, optionally matching N mod 4."""
    half = bits // 2
    for _ in range(2000):
        p = rand_prime(half, rng)
        q = rand_prime(bits - half, rng)
        N = p * q
        if N.bit_length() != bits:
            continue
        if match_n_mod4 is not None and N % 4 != match_n_mod4:
            continue
        return N, min(p, q), max(p, q)
    raise RuntimeError(f"could not build a {bits}-bit mirror")


def build_mirrors(challenges, rng):
    codes, notes = {}, {}
    for c in challenges:
        name, bits = c["name"], c["bits"]
        mirrors = []
        # Mirror 1: matched bit length and N mod 4 (the closest public match for an open code).
        N1, p1, q1 = make_mirror(bits, rng, match_n_mod4=int(c["N"]) % 4)
        mirrors.append(("m1", N1, p1, q1, ["bit_length", "balanced", "N_mod_4"]))
        # Mirror 2: matched bit length only (a second independent balanced draw).
        N2, p2, q2 = make_mirror(bits, rng)
        mirrors.append(("m2", N2, p2, q2, ["bit_length", "balanced"]))
        codes[name] = [{"mirror_id": f"{name}-{mid}", "bits": N.bit_length(),
                        "N": str(N), "p": str(p), "q": str(q), "matches": m}
                       for mid, N, p, q, m in mirrors]
        notes[name] = [dict(observe(N, p, q), mirror_id=f"{name}-{mid}") for mid, N, p, q, _ in mirrors]
    return codes, notes


# --------------------------------------------------------------------------- #
# Test bank: known-factor semiprimes exercising every technique, graded by size.
# --------------------------------------------------------------------------- #

def _powersmooth(bound, bits, rng):
    pool = [p for p in _SP if p <= bound]
    rng.shuffle(pool)
    m = 1
    for p in pool:
        if m.bit_length() >= bits:
            break
        m *= p
    return m


def smooth_prime(bound, bits, rng, plus=False):
    for _ in range(4000):
        m = _powersmooth(bound, bits, rng)
        if m.bit_length() < bits:
            continue
        cand = m - 1 if plus else m + 1
        if is_probable_prime(cand):
            return cand
    raise RuntimeError("no smooth prime")


def nonsmooth_prime(bits, rng):
    for _ in range(100000):
        p = rand_prime(bits, rng)
        if smooth_part(p - 1).bit_length() > 20 and smooth_part(p + 1).bit_length() > 20:
            return p
    raise RuntimeError("no non-smooth prime")


def build_tests(rng, solve_bound_bits=140):
    """Return (codes, notes). Every entry has known p, q. `solve_bound_bits` caps
    which entries we actually run the portfolio on when recording the solving method."""
    entries = []

    def add(label, family, p, q, target, shape):
        p, q = int(min(p, q)), int(max(p, q))
        entries.append({"label": label, "family": family, "N": p * q, "p": p, "q": q,
                        "target_technique": target, "shape": shape})

    # Graded balanced ladder.
    for bits in (24, 32, 40, 48, 56, 64, 80, 96, 112, 128):
        for i in range(3):
            half = bits // 2
            p = rand_prime(half, rng); q = rand_prime(bits - half, rng)
            add(f"balanced-{bits}b-{i}", "balanced", p, q, "progression/ecm",
                f"two ~{half}-bit primes")
    # Special structures.
    add("small-factor", "small_factor", rand_prime(14, rng), rand_prime(140, rng),
        "small_divisor/rho", "tiny prime * large prime")
    pf = rand_prime(100, rng)
    d = pf
    while True:
        d += 2
        if is_probable_prime(d):
            break
    add("close-factors", "close", pf, d, "fermat", "two ~100-bit primes a few apart")
    add("smooth-p-minus-1", "smooth_pm1", smooth_prime(2000, 90, rng), rand_prime(90, rng),
        "pollard_pminus1", "p-1 is 2000-smooth")
    add("smooth-p-plus-1", "smooth_pp1", smooth_prime(2000, 90, rng, plus=True), rand_prime(90, rng),
        "williams_pplus1", "p+1 is 2000-smooth")
    for fb in (40, 48, 56):
        add(f"medium-factor-{fb}b", "medium", nonsmooth_prime(fb, rng), rand_prime(160, rng),
            "ecm", f"{fb}-bit rough prime * 160-bit prime")

    codes, notes = [], []
    for e in entries:
        N = e["N"]
        rec = {"label": e["label"], "family": e["family"], "bits": N.bit_length(),
               "N": str(N), "p": str(e["p"]), "q": str(e["q"]),
               "target_technique": e["target_technique"]}
        codes.append(rec)
        note = {"label": e["label"], "family": e["family"], "shape": e["shape"],
                "p_bits": e["p"].bit_length(), "q_bits": e["q"].bit_length(),
                "gap_bits": (e["q"] - e["p"]).bit_length(),
                "p_minus_1_rough_bits": smooth_part(e["p"] - 1).bit_length(),
                "p_plus_1_rough_bits": smooth_part(e["p"] + 1).bit_length()}
        if N.bit_length() <= solve_bound_bits:
            res = factor_integer(N, options=dict(DEFAULT_OPTIONS))
            note["default_solves"] = res["status"] == "factored"
            note["default_method"] = res["method"]
            note["default_seconds"] = round(res["elapsed_seconds"], 4)
        notes.append(note)
    return codes, notes


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=SEED)
    ap.add_argument("--no-mirrors", action="store_true", help="skip the (slower) big-prime mirrors")
    args = ap.parse_args()

    challenges = json.load(open(os.path.join(HERE, "challenge_codes.json")))["codes"]

    print("challenge_notes ...")
    cnotes = {c["name"]: observe(int(c["N"]), c.get("p"), c.get("q")) for c in challenges}
    json.dump({"schema": "challenge_notes/v1",
               "description": "Public atlas observations per RSA number; a 'verified' block is added when the code is solved.",
               "notes": cnotes}, open(os.path.join(HERE, "challenge_notes.json"), "w"), indent=1)

    if not args.no_mirrors:
        print("mirror_codes / mirror_notes ... (generates matched primes up to ~half the modulus size)")
        mcodes, mnotes = build_mirrors(challenges, random.Random(f"{args.seed}:mirror"))
        json.dump({"schema": "mirror_codes/v1",
                   "description": "Known-factor look-alikes of each challenge: same bit length and N mod 4, "
                                  "balanced factors we generated. Multiple per code for testing different properties.",
                   "mirrors": mcodes}, open(os.path.join(HERE, "mirror_codes.json"), "w"), indent=1)
        json.dump({"schema": "mirror_notes/v1",
                   "description": "Exact per-mirror observations (factors known), parallel to challenge_notes.",
                   "notes": mnotes}, open(os.path.join(HERE, "mirror_notes.json"), "w"), indent=1)

    print("test_codes / test_notes ...")
    tcodes, tnotes = build_tests(random.Random(f"{args.seed}:test"))
    json.dump({"schema": "test_codes/v1",
               "description": "Known-factor semiprimes for testing: a graded balanced ladder plus one family "
                              "per special structure. Every entry has p and q.",
               "count": len(tcodes), "codes": tcodes},
              open(os.path.join(HERE, "test_codes.json"), "w"), indent=1)
    json.dump({"schema": "test_notes/v1",
               "description": "Per-test-code prime properties and the default portfolio's measured outcome.",
               "notes": tnotes}, open(os.path.join(HERE, "test_notes.json"), "w"), indent=1)
    print("done.")


if __name__ == "__main__":
    main()
