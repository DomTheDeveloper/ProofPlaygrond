"""The all-height erasure mask for the rising A339116 teeth.

On each prime row p the column primes run from 2 to the prime before p.
For consecutive columns a,b the open segment pa < N < pb is white; the
endpoints are black. The mask is independent of any selected height.

    python prime_erasure.py --box 1021 1043 1039871 1040399 --weights 1 1 --prime-vertices
    python prime_erasure.py --teeth 1000 --through 1000000 --height 187 --height 188

The bulk index visits only black vertices, over all rows needed for its
height bound. It stores exact one-based A339116 indices. Rows have no
inter-tooth bridges in this model.
"""

import argparse
from bisect import bisect_right
from dataclasses import dataclass
from math import gcd, isqrt


def classify_edge(n, p, a, b):
    """Classify a point on a valid prime-row edge; accepts exact rational heights.

    Supply consecutive column primes a < b and a larger row prime p. At
    endpoints shared by two edges the classification is the same.
    """
    lo, hi = p * a, p * b
    if n == lo or n == hi:
        return "black"
    if lo < n < hi:
        return "white"
    return "outside"


def erased_row_range(n, a, b):
    """Integer labels in the open wedge for consecutive prime columns a,b.

    Every prime in this inclusive range has a white crossing at integer n.
    An empty range means that this wedge erases no rows at that height.
    """
    if n < 1 or not 2 <= a < b:
        raise ValueError("require a positive integer height and 2 <= a < b")
    first = max(b + 1, n // b + 1)
    last = (n - 1) // a
    return range(first, last + 1)


def _primes_through(limit):
    if limit < 2:
        return []
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p * p
            sieve[start::p] = bytes((limit - start) // p + 1)
    return [p for p, flag in enumerate(sieve) if flag]


def tooth_totals(teeth):
    """Counts (white, black) across all integer heights of the first teeth."""
    if teeth < 1:
        raise ValueError("teeth must be positive")
    limit = max(8, 4 * teeth)
    primes = _primes_through(limit)
    while len(primes) <= teeth:
        limit *= 2
        primes = _primes_through(limit)
    black = teeth * (teeth + 1) // 2
    all_crossings = sum(primes[r] * (primes[r-1] - 2) + 1
                        for r in range(1, teeth + 1))
    return all_crossings - black, black


class BlackIndex:
    """Sparse dictionary for all integer heights <= max_height, across all teeth."""

    def __init__(self, max_height):
        if max_height < 1:
            raise ValueError("max_height must be positive")
        self.max_height = max_height
        self.primes = _primes_through(max_height // 2)
        self.vertices = {}
        # Enumerate the shorter cofactor first, then only p for which pq fits.
        for j, q in enumerate(self.primes):
            if q * q >= max_height:
                break
            stop = bisect_right(self.primes, max_height // q)
            for r in range(j + 1, stop):
                self.vertices[q * self.primes[r]] = r * (r - 1) // 2 + j + 1

    def vertex(self, n):
        """Return (i,p,q) for a black dot, or None if this height has none."""
        if not 1 <= n <= self.max_height:
            raise ValueError("height outside the indexed range")
        i = self.vertices.get(n)
        if i is None:
            return None
        r = (1 + isqrt(8 * (i - 1) + 1)) // 2
        c = i - r * (r - 1) // 2
        return i, self.primes[r], self.primes[c - 1]


@dataclass(frozen=True)
class CollisionBox:
    """Exact envelope of the integer projection a*P+b*Q in a row/height box."""
    row_lo: int
    row_hi: int
    height_lo: int
    height_hi: int
    a: int
    b: int
    first_level: int
    last_level: int

    @property
    def level_count(self):
        return max(0, self.last_level - self.first_level + 1)

    def pairs_at_height(self, n):
        """All integer pairs P>Q>=2 in the box at n, via integer quadratics."""
        if not self.height_lo <= n <= self.height_hi:
            raise ValueError("height outside the box")
        for s in range(self.first_level, self.last_level + 1):
            if self.a == 0:
                q, rem = divmod(s, self.b)
                if rem or q < 2:
                    continue
                p, rem = divmod(n, q)
                if not rem and self.row_lo <= p <= self.row_hi and p > q:
                    yield p, q
                continue
            disc = s*s - 4*self.a*self.b*n
            if disc < 0:
                continue
            d = isqrt(disc)
            if d*d != disc:
                continue
            for numerator in sorted({s-d, s+d}):
                p, rem = divmod(numerator, 2*self.a)
                if rem or not self.row_lo <= p <= self.row_hi:
                    continue
                q, rem = divmod(n, p)
                if not rem and 2 <= q < p:
                    yield p, q

    def pairs(self):
        """Enumerate grid points only on surviving curves, never the white interiors.

        Returns integer pairs, including composite coordinates. The prime-vertex
        view checks both coordinates before displaying a point.
        """
        if self.height_lo == self.height_hi:
            yield from self.pairs_at_height(self.height_lo)
            return
        inv = pow(self.a, -1, self.b) if self.b > 1 else 0
        for s in range(self.first_level, self.last_level + 1):
            # Integrality requires P = inv*s (mod b); one progression per curve.
            first = self.row_lo + (s*inv - self.row_lo) % self.b
            for p in range(first, self.row_hi + 1, self.b):
                q = (s-self.a*p)//self.b
                if 2 <= q < p and self.height_lo <= p*q <= self.height_hi:
                    yield p, q


def _convergent(num, den, max_den):
    """Last continued-fraction convergent of num/den with denominator <= max_den."""
    old_a, old_b, a, b = 0, 1, 1, 0
    while den:
        term, rem = divmod(num, den)
        next_a, next_b = term*a+old_a, term*b+old_b
        if next_b > max_den:
            break
        old_a, old_b, a, b = a, b, next_a, next_b
        num, den = den, rem
    return a, b


def collision_box(row_lo, row_hi, height_lo, height_hi, weights=None):
    """Certify a whole rectangle using its boundaries and convexity.

    Every prime collision must be an integer pair with S=a*P+b*Q in the
    returned interval. A choice of weights affects its width alone.
    A continued-fraction approximation to the local slope of N/P is used
    by default; compare G. Hiary, arXiv:1408.2608, Lemmas 3.1-3.2.
    """
    if not (2 <= row_lo <= row_hi and 1 <= height_lo <= height_hi):
        raise ValueError("require ordered positive height bounds and row labels >= 2")
    x = (row_lo + row_hi)//2
    if weights is None:
        a, b = _convergent(height_lo+height_hi, 2*x*x, max(1, 4*(row_hi-x)))
    else:
        a, b = weights
    if a < 0 or b < 1 or gcd(a, b) != 1:
        raise ValueError("weights must be coprime with a >= 0 and b >= 1")
    # At fixed P, aP+bN/P increases with N. At the lower height its
    # minimum is at sqrt(b*N/a), clipped to the row bounds. Two neighboring
    # integers suffice. At the upper height its maximum is at an endpoint.
    turning = isqrt(b*height_lo//a) if a else row_hi
    left = max(row_lo, min(row_hi, turning))
    right = max(row_lo, min(row_hi, turning + 1))
    def ceil_level(p):
        return a*p + (b*height_lo+p-1)//p
    def floor_level(p):
        return a*p + b*height_hi//p
    low = min(ceil_level(left), ceil_level(right))
    high = max(floor_level(row_lo), floor_level(row_hi))
    return CollisionBox(row_lo, row_hi, height_lo, height_hi, a, b, low, high)


def _is_prime_exact(n):
    """Elementary exact verifier for optional enumerated prime vertices."""
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % k for k in range(3, isqrt(n)+1, 2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--teeth", type=int, default=1000,
                        help="number of teeth for the all-heights statistics")
    parser.add_argument("--through", type=int, default=1000000,
                        help="largest height in the bulk black-vertex index")
    parser.add_argument("--height", type=int, action="append", default=[],
                        help="look up a height; repeat for more")
    parser.add_argument("--box", type=int, nargs=4,
                        metavar=("P_MIN", "P_MAX", "N_MIN", "N_MAX"),
                        help="certify a rectangle by bounding its integer projection")
    parser.add_argument("--weights", type=int, nargs=2, metavar=("A","B"))
    parser.add_argument("--prime-vertices", action="store_true",
                        help="enumerate surviving curves and prove primality by trial division; for small boxes")
    args = parser.parse_args()
    try:
        if args.box is not None:
            box = collision_box(*args.box, weights=args.weights)
            print(f"Row labels: {box.row_lo} through {box.row_hi}")
            print(f"Heights: {box.height_lo} through {box.height_hi}")
            print(f"Weights: {box.a}, {box.b}. Possible integer levels: {box.level_count}")
            if box.level_count:
                print(f"Level range: {box.first_level} through {box.last_level}")
            if box.height_lo == box.height_hi and not args.prime_vertices:
                for p, q in box.pairs_at_height(box.height_lo):
                    print(f"Integer point: P={p}, Q={q}, N={p*q}")
            if args.prime_vertices:
                for p, q in box.pairs():
                    if _is_prime_exact(p) and _is_prime_exact(q):
                        print(f"Prime vertex: P={p}, Q={q}, N={p*q}")
            return
        if args.weights or args.prime_vertices:
            parser.error("regional options require --box")
        white, black = tooth_totals(args.teeth)
        print(f"First {args.teeth} teeth across all integer heights: {white:,} white; {black:,} black.")
        atlas = BlackIndex(args.through)
        print(f"Heights 1 through {args.through:,} across all teeth: {len(atlas.vertices):,} black.")
        for height in args.height:
            hit = atlas.vertex(height)
            if hit:
                i, p, q = hit
                print(f"{height}: i={i}, p={p}, q={q}")
            else:
                print(f"{height}: no black vertex")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
