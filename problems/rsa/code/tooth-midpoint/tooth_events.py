"""Jump between exact prime-product vertices across a finite number of A339116 teeth.

Examples:
    python tooth_events.py --teeth 1000 --height 187 --next 5
    python tooth_events.py --teeth 1000 --height 187 --indices 1000 --csv distances.csv

A tooth fixes the larger prime P and visits smaller primes in order. Edges
between successive teeth are excluded. A crossing in [i,i+1) belongs to
slot i; an exact vertex has the distance pair (0,0). Empty CSV cells marked
"null" identify slots with no crossing at the chosen height.
"""

import argparse
from bisect import bisect_left, bisect_right
import csv
from fractions import Fraction
from heapq import heapify, heappop, heappush
from itertools import islice
from math import isqrt
import sys
from typing import NamedTuple


def row_primes(teeth):
    """Return precisely the first teeth+1 primes."""
    if teeth < 1:
        raise ValueError("teeth must be positive")
    limit = max(8, 4 * teeth)
    while True:
        sieve = bytearray([1]) * (limit + 1)
        sieve[:2] = bytes(2)
        for p in range(2, isqrt(limit) + 1):
            if sieve[p]:
                sieve[p*p::p] = bytes((limit - p*p) // p + 1)
        primes = [p for p, flag in enumerate(sieve) if flag]
        if len(primes) > teeth:
            return primes[:teeth+1]
        limit *= 2


class Crossing(NamedTuple):
    slot: int
    row: int
    p: int
    lower_q: int
    upper_q: int
    left: int
    right: int

    @property
    def index(self):
        width = self.left + self.right
        return Fraction(self.slot) if width == 0 else self.slot + Fraction(self.left, width)


def crossings(primes, height):
    """Yield all within-tooth crossings at the supplied integer height."""
    for r, p in enumerate(primes[1:], 1):
        if 2*p > height:
            break
        if p*primes[r-1] < height:
            continue
        j = bisect_left(primes, (height+p-1)//p, 0, r)
        upper = primes[j]
        base = r*(r-1)//2
        if p*upper == height:
            yield Crossing(base+j+1, r, p, upper, upper, 0, 0)
        else:
            lower = primes[j-1]
            yield Crossing(base+j, r, p, lower, upper, height-p*lower, p*upper-height)


class Event(NamedTuple):
    height: int
    index: int
    row: int
    p: int
    q: int


def next_vertices(primes, height):
    """Merge increasing rows and yield black vertices strictly above height.

    Each row contributes at most one pending event. A query starts at the
    first vertex above height in each row, skipping already passed vertices.
    """
    # Row tips increase strictly. Drop all rows whose final vertex has passed.
    lo, hi = 1, len(primes)
    while lo < hi:
        mid = (lo + hi) // 2
        if primes[mid] * primes[mid - 1] <= height:
            lo = mid + 1
        else:
            hi = mid

    # Rows starting above height arrive in increasing order of 2*P.
    next_row = bisect_right(primes, height // 2, 1)
    heap = []
    for r in range(lo, next_row):
        p = primes[r]
        j = bisect_right(primes, height // p, 0, r)
        heap.append((p * primes[j], r, j))
    heapify(heap)

    while heap or next_row < len(primes):
        if next_row < len(primes) and (not heap or 2 * primes[next_row] < heap[0][0]):
            r, j = next_row, 0
            n = 2 * primes[r]
            next_row += 1
        else:
            n, r, j = heappop(heap)
        p = primes[r]
        yield Event(n, r * (r - 1) // 2 + j + 1, r, p, primes[j])
        if j + 1 < r:
            heappush(heap, (p * primes[j + 1], r, j + 1))


def write_slots(stream, primes, height, count, hits):
    """Export up to count existing integer index slots, including empty ones."""
    by_slot = {hit.slot: hit for hit in hits}
    teeth = len(primes)-1
    writer = csv.writer(stream)
    writer.writerow(("height", "slot", "row", "row_prime", "slot_column_prime",
                     "slot_vertex_height", "lower_q", "upper_q", "left", "right", "crossing_index"))
    for i in range(1, min(count, teeth*(teeth+1)//2) + 1):
        r = (1 + isqrt(8*(i-1)+1))//2
        j = i-r*(r-1)//2-1
        p, q = primes[r], primes[j]
        hit = by_slot.get(i)
        fields = (hit.lower_q, hit.upper_q, hit.left, hit.right, hit.index) if hit else ("null",)*5
        writer.writerow((height, i, r, p, q, p*q, *fields))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--teeth", type=int, default=1000)
    parser.add_argument("--height", type=int, default=187)
    parser.add_argument("--indices", type=int, default=1000, help="number of index slots for CSV")
    parser.add_argument("--csv", nargs="?", const="-", metavar="PATH", help="write the slice CSV; omit PATH for stdout")
    parser.add_argument("--next", type=int, default=0, metavar="COUNT", help="show the next COUNT collision heights")
    args = parser.parse_args()
    if args.teeth < 1 or args.height < 1 or args.indices < 0 or args.next < 0:
        parser.error("teeth and height must be positive, indices and next must be nonnegative")
    primes = row_primes(args.teeth)
    log = sys.stderr if args.csv == "-" else sys.stdout
    if args.csv is not None or not args.next:
        hits = list(crossings(primes, args.height))
        black = sum(h.left == h.right == 0 for h in hits)
        print(f"Height {args.height}, first {args.teeth} teeth: {len(hits)-black} white, {black} black.", file=log)
    if args.csv == "-":
        write_slots(sys.stdout, primes, args.height, args.indices, hits)
    elif args.csv:
        with open(args.csv, "w", newline="", encoding="utf-8") as stream:
            write_slots(stream, primes, args.height, args.indices, hits)
    if args.next:
        print("Next collision heights (strictly above this height):", file=log)
        for e in islice(next_vertices(primes, args.height), args.next):
            print(f"{e.height} at i={e.index}, row {e.row}: {e.p} x {e.q}", file=log)


if __name__ == "__main__":
    main()
