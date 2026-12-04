"""Check interval GCD summaries given a factor pair."""

import argparse
import json
from itertools import combinations
from math import gcd, isqrt


def has_multiple(divisor: int, lo: int, width: int) -> bool:
    return width > 0 and lo <= divisor * ((lo + width - 1) // divisor)


def interval_summary(p: int, q: int, lo: int, width: int) -> int:
    return (p if has_multiple(p, lo, width) else 1) * (q if has_multiple(q, lo, width) else 1)


def direct_summary(n: int, lo: int, width: int) -> int:
    residue = 1
    for value in range(lo, lo + width):
        residue = residue * value % n
    return gcd(n, residue)


def check_small() -> int:
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    checked = 0
    for q, p in combinations(primes, 2):
        for lo in range(2 * p + 1):
            for width in range(p + 2):
                expected = direct_summary(p * q, lo, width)
                assert interval_summary(p, q, lo, width) == expected
                checked += 1
    return checked


def check_large() -> dict:
    from sympy import nextprime

    # Generating the input supplies both probable primes to this check.
    p = int(nextprime((7 << 2045) + 19))
    q = int(nextprime((6 << 2045) + 31))
    n = p * q
    root = isqrt(n)
    assert q < root < p and n.bit_length() == 4_096
    cases = (
        ("empty", q, 0, 1),
        ("zero", 0, 1, n),
        ("right endpoint before smaller factor", 2, q - 2, 1),
        ("first full square-root interval", 2, root - 1, q),
        ("right endpoint is the larger factor", q + 1, p - q, p),
        ("through both factors", 2, p - 1, n),
        ("short crossing", q - 64, 129, q),
    )
    for name, lo, width, expected in cases:
        actual = interval_summary(p, q, lo, width)
        # Independently test the first multiple at or after the left endpoint.
        check = 1
        for prime in (p, q):
            if ((lo + prime - 1) // prime) * prime < lo + width:
                check *= prime
        assert actual == check == expected, name
    assert interval_summary(p, q, q - 64, 129) == direct_summary(n, q - 64, 129)
    return {
        "input_bits": n.bit_length(),
        "full_interval_width_bits": (root - 1).bit_length(),
        "checked_intervals": len(cases),
        "supplied_factors": True,
        "factor_generation": "SymPy nextprime on two fixed 2048-bit seeds",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true", help="Also run the 4096-bit supplied-factor check using SymPy.")
    args = parser.parse_args()
    report = {"streamed_reference_checks": check_small()}
    if args.large:
        report["large"] = check_large()
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
