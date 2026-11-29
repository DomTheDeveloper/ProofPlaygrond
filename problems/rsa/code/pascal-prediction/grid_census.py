"""Exact 4-by-4 binary-grid histograms for all 16 linear public offsets."""
import json
from collections import Counter
from pathlib import Path

WITNESS = Path(__file__).resolve().parents[2] / "witness/pascal-prediction/grid-census.json"


def mul4(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return value


def codeword(word, mask):
    offset = (word & mask).bit_count() % 2
    signature = 0
    for x in range(4):
        value = (word & 3) ^ mul4(x, word >> 2)
        for y in range(4):
            bit = ((y & value).bit_count() % 2) ^ offset
            signature |= bit << (4 * x + y)
    return signature


def census():
    # Enumerate the complete radius-three Hamming ball at each center.
    errors = [mask for mask in range(65536) if mask.bit_count() <= 3]
    data = []
    for offset in range(16):
        counts = bytearray(65536)
        words = [codeword(word, offset) for word in range(16)]
        for center in words:
            for error in errors:
                counts[center ^ error] += 1
        frequencies = Counter(counts)
        if sum(counts) != 16 * len(errors):
            raise ArithmeticError("list incidence count differs")
        data.append({"mask": offset, "size_histogram": [frequencies[k] for k in range(17)]})
    return {"field_modulus": 7, "word_bits": 4, "questions": 16, "minimum_hits": 13,
            "tables": 65536, "radius_three_ball": len(errors), "offsets": data}


if __name__ == "__main__":
    output = census()
    if output != json.loads(WITNESS.read_text()):
        raise SystemExit("4-by-4 census mismatch")
    print("All 16 offset histograms match.")
