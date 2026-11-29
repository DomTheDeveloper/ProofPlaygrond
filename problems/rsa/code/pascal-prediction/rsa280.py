"""Replay the public RSA-280 experiment with Python 3.10+ using only the standard library."""
import argparse
import json
from math import gcd, isqrt, prod
from pathlib import Path

from fieldcode import decode_replies, make_replies

N = 1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789
WITNESS = Path(__file__).resolve().parents[2] / "witness" / "pascal-prediction" / "rsa280.json"


def word_from_odd(n, r, k):
    modulus = 1 << k
    return (n * pow(r, -1, modulus) - (r - 1) // 2) % modulus


def odd_root(n, word, k):
    """Unique odd solution of u^2 + (2*word-1)*u = 2*n modulo 2^(k+1)."""
    u = 1
    for j in range(1, k + 1):
        if ((u * (u + 2 * word - 1) - 2 * n) >> j) & 1:
            u += 1 << j
    if (u * (u + 2 * word - 1) - 2 * n) % (1 << (k + 1)):
        raise ArithmeticError("lifting invariant failed")
    return u


def scan_midpoints(n, count):
    start = isqrt(n - 1) + 1
    live = bytearray(b"\x01") * count
    trace = []
    for modulus in (64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        squares = {i * i % modulus for i in range(modulus)}
        for offset in range(modulus):
            if ((start + offset)**2 - n) % modulus not in squares:
                length = len(range(offset, count, modulus))
                live[offset::modulus] = bytes(length)
        trace.append({"modulus": modulus, "survivors": sum(live)})
    offsets = [i for i, keep in enumerate(live) if keep]
    hits = []
    for i in offsets:
        a = start + i
        v = isqrt(a * a - n)
        if v * v == a * a - n:
            hits.append([str(a - v), str(a + v)])
    # The parity improvement here uses the public N = 5 (mod 8).
    if n % 8 != 5:
        raise ValueError("the final midpoint parity bound assumes N = 5 mod 8")
    next_odd = (start + count) | 1
    minimum_gap = 2 * (isqrt(next_odd * next_odd - n - 1) + 1)
    return {"start": str(start), "count": count, "filters": trace,
            "square_tests": len(offsets), "square_hits": hits,
            "first_unexcluded_odd_midpoint": str(next_odd),
            "gap_lower_bound": str(minimum_gap),
            "gap_minimum_bit_length": minimum_gap.bit_length()}, offsets


def compute():
    root = isqrt(N)
    top = root if root & 1 else root - 1
    candidates = [top - 2 * j for j in range(97)]
    residue = prod(candidates) % N
    words = [word_from_odd(N, c, 463) for c in candidates]
    if len(set(words)) != 97 or [odd_root(N, w, 463) for w in words] != candidates:
        raise ArithmeticError("full length word/candidate correspondence failed")
    rows = make_replies(N, words[:2], 51)
    rank, recovered = decode_replies(rows, 51)
    decoded_factors = sorted((odd_root(N, w, 463) for w in recovered), reverse=True)
    if sorted(recovered) != sorted(words[:2]):
        raise ArithmeticError("decoder mismatch")
    scan, offsets = scan_midpoints(N, 1 << 20)
    field, degree = 1 << 17, 27
    cap = field * (field + 97 * degree) // 2
    threshold = (51 * field**2 + 99) // 100
    return {
        "N": str(N), "bits": N.bit_length(), "root": str(root), "N_mod_8": N % 8,
        "menu": {"size": len(candidates), "low": str(candidates[-1]), "high": str(top),
                 "product_residue": str(residue), "product_gcd": gcd(residue, N),
                 "individual_gcds": [gcd(r, N) for r in candidates],
                 "distinct_full_words": len(set(words))},
        "midpoints": scan, "surviving_offsets": offsets,
        "sparse": {"word_bits": 463, "degree": 51, "field_modulus": 529, "rank": rank,
                   "rows": len(rows), "replies": 16 * len(rows), "flips": len(rows),
                   "row_words_hex": "".join(f"{v:04x}" for v in rows),
                   "decoded_count_words": [str(w) for w in recovered],
                   "proposed_divisors": [str(r) for r in decoded_factors],
                   "gcds": [gcd(r, N) for r in decoded_factors]},
        "grid": {"field": field, "degree": degree, "questions": field**2,
                 "maximum_hits": cap, "threshold_hits": threshold,
                 "shortfall": threshold - cap},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare every field to the recorded witness")
    args = parser.parse_args()
    output = compute()
    if args.check:
        if json.loads(WITNESS.read_text(encoding="utf-8")) != output:
            raise SystemExit("replay differs from the recorded witness")
        print("All RSA-280 witness fields match.")
    else:
        print(json.dumps(output, indent=2))
