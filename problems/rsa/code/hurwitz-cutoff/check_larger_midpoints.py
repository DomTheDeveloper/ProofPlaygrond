"""Measure complete balanced half-windows on four fixed synthetic inputs."""

import argparse
import json
import platform
import sys
from time import perf_counter

from implicit_rank import LocalMaskRank
from prefix_rank import _allowed, _odd_prime, balanced_window
from verify_cutoff import primes_through


# The next primes above these percentages of 2^(bits/2) specify each fixture.
# Both the fixture rule and the two cutoffs are independent of the observed ranks.
FIXTURES = {90: (69, 133), 92: (82, 108), 96: (69, 133), 100: (82, 108)}


def next_odd_prime(start):
    candidate = (start + 1) | 1
    while not _odd_prime(candidate):
        candidate += 2
    return candidate


def measure(n, cutoff):
    low, high = balanced_window(n)
    mid = (low + high) // 2
    primes = primes_through(cutoff)[1:]
    _allowed.cache_clear()
    _odd_prime.cache_clear()
    start = perf_counter()
    index = LocalMaskRank(n, primes, width_hint=high-low+1)
    ready = perf_counter()
    left = index.count(low, mid)
    divided = perf_counter()
    right = index.count(mid+1, high)
    done = perf_counter()
    if left == 0 and right > 0:
        side = "right"
    elif right == 0 and left > 0:
        side = "left"
    else:
        side = None
    return dict(cutoff=cutoff, test_primes=len(primes), left=left, right=right,
                certified_side=side, singleton=(left+right == 1),
                stride=index.stride, wheel_lanes=len(index.lanes), block_bits=index.block,
                build_seconds=round(ready-start, 6), left_seconds=round(divided-ready, 6),
                right_seconds=round(done-divided, 6), total_seconds=round(done-start, 6))


def run(bits):
    small, large = FIXTURES[bits]
    scale = 1 << (bits//2)
    q = next_odd_prime(scale*small//100)
    p = next_odd_prime(scale*large//100)
    n = q*p
    low, high = balanced_window(n)
    mid = (low + high) // 2
    u = (p + q) // 2
    assert n.bit_length() == bits and q < p <= 2*q
    assert low <= u <= high and u*u-n == ((p-q)//2)**2
    true_side = "left" if u <= mid else "right"
    measurements = []
    for cutoff in (199, 251):
        row = measure(n, cutoff)
        assert row[true_side] >= 1
        assert row["certified_side"] in (None, true_side)
        if measurements:
            assert row["left"] <= measurements[0]["left"]
            assert row["right"] <= measurements[0]["right"]
        measurements.append(row)
        print(f'{bits} bits, cutoff {cutoff}: {row["left"]} / {row["right"]}'
              f' in {row["total_seconds"]:.2f} s', file=sys.stderr, flush=True)
        if row["singleton"]:
            break
    return dict(bits=bits, n=n, fixture_q=q, fixture_p=p, low=low, mid=mid, high=high,
                width=high-low+1, true_side=true_side, measurements=measurements)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, choices=FIXTURES, nargs="+", default=list(FIXTURES))
    args = parser.parse_args()
    rows = [run(bits) for bits in args.bits]
    print(json.dumps(dict(python=platform.python_version(), machine=platform.machine(),
                          timing="single process, one run per input and cutoff",
                          rows=rows), indent=2))
