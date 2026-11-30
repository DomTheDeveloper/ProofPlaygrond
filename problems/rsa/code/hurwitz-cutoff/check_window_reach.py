"""Count full balanced midpoint windows on fixed fixtures using disjoint shards."""

import argparse
import json
import multiprocessing as mp
import os
import platform
import sys
from time import perf_counter

from check_larger_midpoints import next_odd_prime
from implicit_rank import LocalMaskRank
from prefix_rank import _allowed, _odd_prime, balanced_window
from verify_cutoff import primes_through


# The 100-bit fixture is the earlier published control. New fixtures continue
# its alternating percentage rule. Neither the cutoffs nor the endpoints are fitted.
FIXTURES = {100: (82, 108), 104: (69, 133), 108: (82, 108)}
MODEL = None


def count_piece(piece):
    return MODEL.count(*piece)


def partition(low, stop, parts):
    """Disjoint inclusive ranges covering [low, stop)."""
    return [(low+(stop-low)*j//parts, low+(stop-low)*(j+1)//parts-1)
            for j in range(parts)]


def measure(n, workers):
    global MODEL
    lo, hi = balanced_window(n)
    mid = (lo+hi)//2
    n_parts = 2*workers
    intervals = partition(lo, mid+1, n_parts) + partition(mid+1, hi+1, n_parts)
    assert intervals[0][0] == lo and intervals[-1][1] == hi
    assert all(x[1]+1 == y[0] for x, y in zip(intervals, intervals[1:]))
    assert intervals[n_parts-1][1] == mid
    primes = primes_through(251)[1:]
    _allowed.cache_clear()
    _odd_prime.cache_clear()
    start = perf_counter()
    MODEL = LocalMaskRank(n, primes, width_hint=hi-lo+1)
    ready = perf_counter()
    # On Linux the workers inherit this same read-only index. They receive only
    # interval endpoints. All pieces are counted, even after a survivor is found.
    context = mp.get_context("fork")
    with context.Pool(workers) as pool:
        pending = [pool.apply_async(count_piece, (interval,)) for interval in intervals]
        counts = []
        for j, result in enumerate(pending, 1):
            counts.append(result.get())
            if j % workers == 0:
                print(f"{n.bit_length()} bits: {j}/{len(pending)} pieces collected",
                      file=sys.stderr, flush=True)
    done = perf_counter()
    row = dict(low=lo, mid=mid, high=hi, width=hi-lo+1, cutoff=251,
               test_primes=len(primes), workers=workers, shards_per_half=n_parts,
               wheel_period=MODEL.stride, wheel_lanes=len(MODEL.lanes), block_bits=MODEL.block,
               left_shard_counts=counts[:n_parts], right_shard_counts=counts[n_parts:],
               left=sum(counts[:n_parts]), right=sum(counts[n_parts:]),
               build_seconds=round(ready-start, 6), query_seconds=round(done-ready, 6),
               total_seconds=round(done-start, 6))
    MODEL = None
    return row


def run(bits, workers):
    first, second = FIXTURES[bits]
    scale = 1 << (bits//2)
    q, p = (next_odd_prime(scale*r//100) for r in (first, second))
    n = p*q
    assert n.bit_length() == bits and q < p <= 2*q
    row = measure(n, workers)
    u = (p+q)//2
    assert row["low"] <= u <= row["high"] and u*u-n == ((p-q)//2)**2
    side = "left" if u <= row["mid"] else "right"
    assert row[side] >= 1
    if bits == 100:
        assert (row["left"], row["right"]) == (1, 0)
    row.update(bits=bits, n=n, fixture_q=q, fixture_p=p, true_side=side)
    print(f'{bits} bits: {row["left"]} / {row["right"]} in {row["total_seconds"]:.3f} s',
          file=sys.stderr, flush=True)
    return row


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, choices=FIXTURES, nargs="+", default=list(FIXTURES))
    parser.add_argument("--workers", type=int, default=min(8, len(os.sched_getaffinity(0))))
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("workers must be positive")
    for b in args.bits:
        record = run(b, args.workers)
        record.update(python=platform.python_version(), machine=platform.machine())
        print(json.dumps(record), flush=True)
