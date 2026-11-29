"""A 2048-bit semiprime with three prescribed carry heights and an identical two-carry past."""
import json
from math import isqrt
from pathlib import Path

from flint import fmpz
from experiments import carries, features


def prime_in_class(lower, residue, modulus):
    value = lower + (residue - lower) % modulus
    while not fmpz(value).is_probable_prime():
        value += modulus
    assert fmpz(value).is_prime()
    return value


def build_example():
    modulus = 1 << 880
    p_low = sum(1 << (8*j) for j in range(14))
    blocks = ((4, 129), (8, 385), (12, 641))
    q_low = 1 + sum(1 << (start+8*j) for length, start in blocks for j in range(length))
    p = prime_in_class(83 * (1 << 1024) // 100, p_low, modulus)
    q = prime_in_class(92 * (1 << 1024) // 100, q_low, modulus)
    n = p * q
    assert n.bit_length() == 2048
    trace = carries(p, q)
    root = isqrt(n)
    marks = {}
    for length, start in blocks:
        indices = [start+8*j for j in range(length-1, 14)]
        marks[length//2] = indices
        for i in indices:
            x = features("public8", i, trace[:i], n, root)
            assert x == (1, 0, 0, i+1, 0, 0, (root>>i)&1, 0)
            assert trace[i] == length//2
        assert len(indices) >= 3
    return dict(n=str(n), p=str(p), q=str(q), both_primality_proved=True,
                last_low_bit=879, marked_columns=marks)


if __name__ == "__main__":
    result = build_example()
    Path(__file__).with_name("marked_example.json").write_text(json.dumps(result, indent=2)+"\n")
    print(result["marked_columns"])
