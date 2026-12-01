"""Low private-exponent RSA: Wiener's attack (and the Boneh-Durfee boundary).

A different weakness class from the rest of the suite: it needs the PUBLIC
EXPONENT e, not just N. When the private exponent d is small, the key is broken
from (N, e) alone -- no factoring effort in the usual sense.

Wiener (1990): if d < (1/3) N^(1/4), then k/d is a convergent of the continued
fraction of e/N (because e*d = 1 + k*phi and phi ~ N). Each convergent k/d yields
a candidate phi = (e*d - 1)/k, and phi pins p+q = N - phi + 1, so z^2 - (p+q)z + N
splits -> p, q. Pure continued fractions, exact, no lattice.

Boneh-Durfee (1999) lift the bound to d < N^0.292 with a bivariate Coppersmith
lattice on f(x,y) = x(N+1-y) + 1 (mod e); that is the stronger, heavier attack and
is noted here as the boundary, not implemented. Wiener already demonstrates the
class and the clean exact break up to ~N^0.25.

Honest scope: this breaks keys that chose a SMALL d (for fast decryption) -- a
known implementation mistake. It says nothing about a normal key with a random
full-size d (e.g. RSA-280), where d/N^(1/4) is astronomically large and no
convergent reveals it. Standard library only.
"""
import json
import os
import sys
from math import isqrt, gcd
from random import Random

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from strategies import is_probable_prime

OUT = os.path.join(HERE, "codes", "low_exponent_challenges.json")
SEED = 1990


def _rand_prime(bits, rng):
    while True:
        n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if is_probable_prime(n):
            return n


def _continued_fraction(a, b):
    """Partial quotients of a/b."""
    out = []
    while b:
        out.append(a // b)
        a, b = b, a % b
    return out


def _convergents(cf):
    """(k, d) convergents from the partial quotients."""
    num0, den0, num1, den1 = 1, 0, cf[0], 1
    yield num1, den1
    for q in cf[1:]:
        num0, num1 = num1, q * num1 + num0
        den0, den1 = den1, q * den1 + den0
        yield num1, den1


def wiener_attack(N, e):
    """Recover (p, q) from a low-d RSA public key, or None."""
    for k, d in _convergents(_continued_fraction(e, N)):
        if k == 0:
            continue
        if (e * d - 1) % k:
            continue
        phi = (e * d - 1) // k
        s = N - phi + 1                      # = p + q
        disc = s * s - 4 * N
        if disc < 0:
            continue
        r = isqrt(disc)
        if r * r == disc and (s + r) % 2 == 0:
            p, q = (s + r) // 2, (s - r) // 2
            if p * q == N and 1 < p < N:
                return (p, q) if p < q else (q, p)
    return None


def make_low_d_key(bits, rng, d_bits=None):
    """RSA key with a deliberately small d (Wiener-breakable: d < ~N^(1/4))."""
    hb = bits // 2
    while True:
        p = _rand_prime(hb, rng)
        q = _rand_prime(bits - hb, rng)
        if p == q:
            continue
        N = p * q
        if N.bit_length() != bits:
            continue
        phi = (p - 1) * (q - 1)
        # choose d < N^(1/4) / 3 (Wiener bound), odd, coprime to phi
        bound = isqrt(isqrt(N)) // 3
        db = bound.bit_length() - 2 if d_bits is None else d_bits
        if db < 3:
            continue
        for _ in range(200):
            d = rng.randrange(1 << (db - 1), 1 << db) | 1
            if d < bound and gcd(d, phi) == 1:
                e = pow(d, -1, phi)
                return {"p": p, "q": q, "N": N, "e": e, "d": d}


def _verify():
    rng = Random(SEED)
    out = {"wiener_broken": 0, "sizes": []}
    for bits in (128, 192, 256, 384, 512):
        key = make_low_d_key(bits, rng)
        res = wiener_attack(key["N"], key["e"])
        assert res is not None and res[0] * res[1] == key["N"], bits
        assert set(res) == {key["p"], key["q"]}
        out["wiener_broken"] += 1
        out["sizes"].append({"bits": key["N"].bit_length(),
                             "d_bits": key["d"].bit_length(),
                             "N_fourth_root_bits": isqrt(isqrt(key["N"])).bit_length()})
    # control: a NORMAL full-size d is NOT broken by Wiener
    hb = 128
    p, q = _rand_prime(hb, rng), _rand_prime(hb, rng)
    N = p * q
    phi = (p - 1) * (q - 1)
    e = 65537
    while gcd(e, phi) != 1:
        e += 2
    out["normal_key_broken"] = wiener_attack(N, e) is not None
    assert out["normal_key_broken"] is False
    return out


def _emit():
    rng = Random(SEED + 1)
    doc = {"schema": "low_exponent_challenges/v1", "seed": SEED + 1,
           "description": "RSA keys with a small private exponent d (< ~N^1/4), "
                          "broken from (N,e) by Wiener's continued-fraction attack. "
                          "Needs the public exponent, not just N.",
           "bound": "Wiener d < (1/3) N^(1/4); Boneh-Durfee lattice lifts to N^0.292",
           "keys": []}
    for bits in (256, 512, 1024, 2048):
        key = make_low_d_key(bits, rng)
        res = wiener_attack(key["N"], key["e"])
        doc["keys"].append({"bits": key["N"].bit_length(), "d_bits": key["d"].bit_length(),
                            "N": str(key["N"]), "e": str(key["e"]),
                            "broken": res is not None and res[0] * res[1] == key["N"]})
    json.dump(doc, open(OUT, "w"), indent=1)
    return doc


if __name__ == "__main__":
    v = _verify()
    print(json.dumps(v, indent=1))
    doc = _emit()
    for k in doc["keys"]:
        print(f"  {k['bits']:>4}b key, d={k['d_bits']}b -> broken={k['broken']}")
    print("Wiener low-d attack verified: small-d keys broken from (N,e) up to "
          "2048-bit; a normal full-size-d key is untouched. Boneh-Durfee lattice "
          "extends the bound to N^0.292. Needs e; says nothing about RSA-280.")
