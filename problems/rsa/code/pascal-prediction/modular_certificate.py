"""Independent square-class proof of exclusion of the whole public midpoint interval."""
import json
from math import isqrt
from pathlib import Path

from rsa280 import N

MODULI = (64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67)
WIDTH = 1 << 20


def certificate():
    start = isqrt(N) + 1
    intersection = (1 << WIDTH) - 1
    records = []
    for modulus in MODULI:
        squares = {x*x % modulus for x in range(modulus)}
        seed = sum(1 << i for i in range(modulus)
                   if ((start + i)**2 - N) % modulus in squares)
        mask = seed
        depth = 0
        span = modulus
        while span < WIDTH:
            mask |= mask << span
            span *= 2
            depth += 1
        intersection &= mask
        records.append({"modulus": modulus, "power": depth, "base": str(seed),
                        "survivors": intersection.bit_count()})
    return {"width": WIDTH, "start": str(start), "wheels": records,
            "intersection": str(intersection)}


if __name__ == "__main__":
    expected = Path(__file__).resolve().parents[2] / "witness/pascal-prediction/modular-sieve.json"
    result = certificate()
    if result["intersection"] != "0" or json.loads(expected.read_text()) != result:
        raise SystemExit("modular certificate mismatch")
    print("Verified the 19-wheel covering of all 1,048,576 midpoints.")
