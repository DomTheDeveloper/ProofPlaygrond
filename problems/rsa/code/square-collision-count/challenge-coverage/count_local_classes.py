"""Bound the number of RSA-280 collision counts passing finite congruence tests.

Run next to challenge-runs.csv. No residue tuples or global candidates are
constructed. The historical generation rule p = q = 2 (mod 3) is an input
assumption for this RSA-280 audit.
"""

import csv
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path


RSA280_SHA256 = "dce74454b41b3a4c7a0f84f5be775245ab0464820474478c4f3f2f4f8a99551b"


def count_bounds(n, checked_through, fermat_steps):
    """Use the failed odd prefix and failed consecutive midpoint tests."""
    s = checked_through + 2
    if checked_through < 1 or checked_through % 2 == 0 or not 0 <= fermat_steps:
        raise ValueError("expected an odd prefix endpoint and a nonnegative step count")
    if s > isqrt(n):
        raise ValueError("the excluded prefix is incompatible with a failed semiprime run")
    a0 = isqrt(n - 1) + 1
    return max(0, 4*n + 1 - 2*(s + n//s)), 4*n + 1 - 4*(a0 + fermat_steps)


def progression(n):
    """Combine 9 | C with C = 2N-1 mod 8 (mod 16 if N = 3 mod 4)."""
    if n % 6 != 1:
        raise ValueError("the assumed distinct odd prime factors are both 2 modulo 3")
    step = 16 if n % 4 == 3 else 8
    return 9*((2*n - 1)*pow(9, -1, step) % step), 9*step


def progression_size(lo, hi, residue, stride):
    first = lo + (residue - lo) % stride
    return max(0, (hi - first)//stride + 1)


def odd_primes_from_five():
    ell = 5
    while True:
        if all(ell % d for d in range(3, isqrt(ell) + 1, 2)):
            yield ell
        ell += 2


def class_count(n, ell):
    """Size of the x + N/x image in F_ell, for prime ell not dividing 2N."""
    character = pow(n % ell, (ell - 1)//2, ell)
    if character not in (1, ell - 1):
        raise ValueError("quadratic character must be nonzero")
    return (ell + (1 if character == 1 else -1))//2


def aggregate_bounds(positions, period, classes):
    """A full period contributes classes; its tail adds at most min(t,classes)."""
    full_periods, tail = divmod(positions, period)
    lower = full_periods * classes
    return lower, lower + min(tail, classes)


def audit(n, checked_through, fermat_steps):
    lo, hi = count_bounds(n, checked_through, fermat_steps)
    residue, stride = progression(n)
    positions = progression_size(lo, hi, residue, stride)
    period, classes = 1, 1
    primes = []
    for ell in odd_primes_from_five():
        if period * ell > positions:
            break
        period *= ell
        classes *= class_count(n, ell)
        primes.append(ell)

    # 4 is invertible at each chosen prime, so the map from collision counts
    # to factor sums is affine and bijective locally. CRT multiplies the
    # class sizes since the stride and all chosen primes are pairwise coprime.
    lower, upper = aggregate_bounds(positions, period, classes)
    full, tail = divmod(positions, period)
    return {
        "count_interval_lower": str(lo), "count_interval_upper": str(hi),
        "public_residue": residue, "public_stride": stride,
        "progression_positions": str(positions),
        "sieve_primes": primes, "period_in_progression_indices": str(period),
        "classes_per_full_period": str(classes), "full_periods": full,
        "tail_positions": str(tail), "survivors_lower": str(lower),
        "survivors_upper": str(upper),
    }


def main():
    path = Path(__file__).with_name("challenge-runs.csv")
    with path.open(newline="", encoding="utf-8") as source:
        rows = [row for row in csv.DictReader(source) if row["label"] == "RSA-280"]
    if len(rows) != 1 or sha256(rows[0]["N"].encode("ascii")).hexdigest() != RSA280_SHA256:
        raise ValueError("expected the unique canonical RSA-280 decimal modulus")
    row = rows[0]
    record = audit(int(row["N"]), int(row["checked_through"]), int(row["fermat_steps"]))
    lower, upper = int(record["survivors_lower"]), int(record["survivors_upper"])
    classes = int(record["classes_per_full_period"])
    if not (record["full_periods"] == 14 and lower == 14*classes
            and upper == 15*classes and 2**781 < lower <= upper < 2**782):
        raise ValueError("the supplied run does not reproduce the recorded 782-bit bounds")
    print(json.dumps({"label": "RSA-280", "N_decimal_sha256": RSA280_SHA256, **record}, indent=2))


if __name__ == "__main__":
    main()
