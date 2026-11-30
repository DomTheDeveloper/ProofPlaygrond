from bisect import bisect_right
import csv
from math import isqrt
from pathlib import Path

DEFAULT_OUTPUT = Path(__file__).resolve().parents[3] / "artifacts" / "sawtooth-search-v"


def primes_up_to(n):
    sieve = bytearray(b"\1") * (n + 1)
    sieve[:2] = b"\0\0"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i*i::i] = bytes((n - i*i) // i + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def map_pairs(p_exclusive=2000):
    primes = primes_up_to(p_exclusive-1)
    return [(p, q) for q in primes if q >= 5
            for p in primes[bisect_right(primes, q):bisect_right(primes, 2*q)]]


def products(limit, balanced=False):
    largest = isqrt(2*limit) if balanced else limit // 2
    primes = primes_up_to(largest)
    pairs = []
    for i, q in enumerate(primes):
        if q*q >= limit:
            break
        upper = min(2*q, limit // q) if balanced else limit // q
        pairs.extend((p*q, p, q) for p in primes[i+1:bisect_right(primes, upper)])
    return sorted(pairs)


def write_rows(path, rows, fields=None):
    with path.open("w", newline="", encoding="utf-8") as out:
        writer = csv.DictWriter(out, fieldnames=fields if fields is not None else list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
