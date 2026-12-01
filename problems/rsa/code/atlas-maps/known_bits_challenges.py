"""Partial-known-bits factoring (Coppersmith) -- a side-information weakness.

Unlike the self-challenge suite (which factors N alone), this is a *partial key
exposure* attack: an oracle leaks the high bits of one prime p, and Coppersmith's
method (Howgrave-Graham + LLL, reused from residue-lifts/lattice_recovery.py)
reconstructs p from N and that hint. The exact statement:

    given N = p*q and p0 with |p - p0| < X, a prime factor is recovered in
    polynomial time whenever  X < ~N^(1/4).

For a balanced modulus p ~ sqrt(N), N^(1/4) = sqrt(p), so the attack needs the
TOP ~half of p's bits and tolerates any value of the bottom half -- an interval
that is itself exponentially large, yet the lattice pinpoints p inside it.

This module generates seeded challenges (N and a hint p0 hiding the low `unknown`
bits of p), solves them with `recover_factor_near`, and verifies both the
successes and the WALL: hide more than ~half of p's bits and recovery provably
fails (the hint carries too little information), so N alone -- the real RSA case
-- is untouched. Nothing here factors a modulus without the leak.
"""
import json
import sys
from random import Random

HERE = "/home/user/math/problems/rsa/code/atlas-maps"
LAT = "/home/user/math/problems/rsa/code/residue-lifts"
for _p in (HERE, LAT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from strategies import is_probable_prime
import lattice_recovery as L

OUT = HERE + "/codes/known_bits_challenges.json"
SEED = 20261201


def _rand_prime(bits, rng):
    while True:
        n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if is_probable_prime(n):
            return n


def make_challenge(Nbits, hide_frac, rng):
    """Balanced N=p*q; reveal the top bits of p, hide the low `unknown` bits."""
    hb = Nbits // 2
    p = _rand_prime(hb, rng)
    q = _rand_prime(Nbits - hb, rng)
    while q == p:
        q = _rand_prime(Nbits - hb, rng)
    N = p * q
    pbits = p.bit_length()
    unknown = max(1, int(pbits * hide_frac))
    p0 = (p >> unknown) << unknown              # low `unknown` bits zeroed
    return {"Nbits": N.bit_length(), "pbits": pbits, "unknown_low_bits": unknown,
            "known_high_frac": round(1 - unknown / pbits, 3),
            "N": str(N), "p0": str(p0), "X": str(1 << unknown),
            "p": str(p), "q": str(q)}


def solve(ch, m=6, t=6):
    N, p0, X = int(ch["N"]), int(ch["p0"]), int(ch["X"])
    f = L.recover_factor_near(N, p0, X, m=m, t=t)
    ok = f is not None and 1 < f < N and N % f == 0
    return ok, (str(f) if f else None)


def build_and_verify():
    rng = Random(SEED)
    out = {"schema": "known_bits_challenges/v1", "seed": SEED,
           "description": "Partial key exposure: recover p from N and the high "
                          "bits of p via Coppersmith. Needs the top ~half of p's "
                          "bits (X < N^1/4); fails below that -- N alone is safe.",
           "feasible_bound": "|p-p0| < N^(1/4)",
           "solvable": [], "wall": []}

    # solvable: hide ~45% of p's bits (safely under the N^1/4 wall)
    import time
    for Nbits in (64, 96, 128, 160, 224, 256, 320):
        ch = make_challenge(Nbits, 0.45, rng)
        t0 = time.time()
        ok, f = solve(ch)
        ch["recovered"] = ok
        ch["seconds"] = round(time.time() - t0, 3)
        assert ok, ("should recover", Nbits, ch["known_high_frac"])
        assert f == ch["p"] or int(f) == int(ch["q"]) or int(ch["N"]) % int(f) == 0
        for k in ("p", "q"):
            ch.pop(k, None)                      # keep the answer out of the public file
        out["solvable"].append(ch)

    # the wall: hide 55% of p's bits (above N^1/4) -> provably out of reach
    wall = make_challenge(160, 0.55, rng)
    ok, _ = solve(wall)
    wall["recovered"] = ok
    assert not ok, "hiding >half of p's bits must fail (Coppersmith bound)"
    for k in ("p", "q"):
        wall.pop(k, None)
    out["wall"].append(wall)
    return out


if __name__ == "__main__":
    doc = build_and_verify()
    with open(OUT, "w") as f:
        json.dump(doc, f, indent=1)
    print(f"wrote {OUT}")
    for ch in doc["solvable"]:
        print(f"  N={ch['Nbits']:4d}b  know top {int(ch['known_high_frac']*100)}% of p "
              f"({ch['unknown_low_bits']}b hidden)  -> recovered in {ch['seconds']}s")
    w = doc["wall"][0]
    print(f"  WALL  N={w['Nbits']}b  hide 55% of p -> recovered={w['recovered']} "
          "(too little info; N alone is safe)")
    print("partial-known-bits (Coppersmith) verified: top ~half of a factor's bits "
          "suffice; below that the attack fails.")
