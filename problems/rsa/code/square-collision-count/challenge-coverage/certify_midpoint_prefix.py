"""Verify a finite interval of Fermat centers for the original RSA-280 challenge."""

import csv
from hashlib import sha256
from itertools import islice
import json
from math import isqrt
from pathlib import Path

import numpy as np

from count_local_classes import RSA280_SHA256, odd_primes_from_five, progression


def offset_masks(n, start, primes):
    """Whether (start + offset)^2 - n is a quadratic residue, including zero."""
    masks = []
    for prime in primes:
        squares = {x*x % prime for x in range(prime)}
        allowed = [((start % prime + d)**2 - n) % prime in squares for d in range(prime)]
        masks.append((prime, np.array(allowed, dtype=bool)))
    return masks


def prefix_survivors(n, width, primes, *, use_generator=False):
    """Count compatible offsets in [0,width) without integral square-root trials."""
    if not 0 <= width < 1 << 60:
        raise ValueError("offset width exceeds this checker's signed 64-bit range")
    start = isqrt(n - 1) + 1
    period, first = 1, 0
    if use_generator:
        residue, stride = progression(n)
        # C = 4*n+1-4*a determines a single class for a modulo stride/4.
        if (4*n + 1 - residue) % 4:
            raise ValueError("inconsistent center residue")
        period = stride // 4
        first = ((4*n + 1 - residue)//4 - start) % period
    offsets = np.array([first], dtype=np.int64)
    masks = offset_masks(n, start, primes)
    wheel_size = min(6, len(masks))
    for prime, mask in masks[:wheel_size]:
        lifts = offsets[:, None] + period*np.arange(prime, dtype=np.int64)
        offsets = lifts[mask[lifts % prime]]
        period *= prime

    periods = (width + period - 1)//period
    total = 0
    after_wheel = 0
    for page in range(0, periods, 8):
        shifts = period*np.arange(page, min(page+8, periods), dtype=np.int64)
        batch = (offsets[:, None] + shifts).ravel()
        batch = batch[batch < width]
        after_wheel += batch.size
        for prime, mask in masks[wheel_size:]:
            if batch.size == 0:
                break
            batch = batch[mask[batch % prime]]
        total += batch.size
    return int(after_wheel), int(total)


def main():
    with Path(__file__).with_name("challenge-runs.csv").open(newline="") as source:
        row, = (r for r in csv.DictReader(source) if r["label"] == "RSA-280")
    if sha256(row["N"].encode("ascii")).hexdigest() != RSA280_SHA256:
        raise ValueError("modulus does not match RSA-280")
    n = int(row["N"])
    primes = list(islice(odd_primes_from_five(), 116))
    width = 1 << 36
    after_wheel, survivors = prefix_survivors(n, width, primes)
    generator_wheel, generator_survivors = prefix_survivors(n, width, primes, use_generator=True)
    if survivors:
        raise ValueError("the requested prefix contains unexcluded centers")
    frontier = isqrt(n-1) + 1 + width
    # The proper center is integral and at least frontier.
    # Hence its positive half-gap is at least ceil(sqrt(frontier²−N)).
    gap_lower_bound = 2*(isqrt(frontier*frontier - n - 1)+1)
    print(json.dumps({"label": "RSA-280", "modulus_sha256": RSA280_SHA256,
                      "start": str(isqrt(n - 1)+1), "inclusive_first_offset": 0,
                      "exclusive_last_offset": width, "filter_prime_range": [5,primes[-1]],
                      "filter_prime_count": len(primes), "after_first_six_primes": after_wheel,
                      "surviving_centers": survivors,
                      "with_generator_after_first_six_primes": generator_wheel,
                      "with_generator_surviving_centers": generator_survivors,
                      "factor_gap_lower_bound": str(gap_lower_bound),
                      "upper_count_after_prefix": str(4*n+1-4*frontier)}, indent=2))


if __name__ == "__main__":
    main()
