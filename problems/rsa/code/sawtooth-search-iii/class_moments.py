"""Exact level-one Hurwitz moments. Direct enumeration for small examples."""

from dataclasses import dataclass
from math import isqrt


def six_hurwitz(d: int) -> int:
    """Return 6 H(d) for positive d, including imprimitive reduced forms."""
    if d <= 0:
        raise ValueError("expected a positive discriminant magnitude")
    if d % 4 not in (0, 3):
        return 0
    total = 0
    for a in range(1, isqrt(d // 3) + 1):
        # A reduced representative has |b| <= a <= c. On either
        # equality boundary, only the representative with b >= 0 is used.
        for b in range(-a + ((d + a) % 2), a + 1, 2):
            c, remainder = divmod(b*b + d, 4*a)
            if remainder or c < a or (b < 0 and (b == -a or c == a)):
                continue
            if a == b == c:
                total += 2
            elif b == 0 and a == c:
                total += 3
            else:
                total += 6
    return total


@dataclass(frozen=True)
class Moments:
    u: int
    v: int

    def compare_row(self, n: int, row: int) -> int:
        """Compare the larger prime with the proposed row for these moments."""
        cut = 2*(n + row)
        return (self.u > cut) - (self.u < cut)


def moments(n: int) -> Moments:
    """Compute both signed sums, including both signs of each nonzero trace."""
    if n < 2 or isqrt(n)**2 == n:
        raise ValueError("expected a positive nonsquare greater than one")
    u = v = 0
    for t in range(isqrt(4*n) + 1):
        weight = six_hurwitz(4*n - t*t)
        if t:
            weight *= 2
        u += weight
        v += (n - t*t)*weight
    if u % 6 or v % 6:
        raise ArithmeticError("trace sums are expected to be integral")
    return Moments(u // 6, v // 6)


def getPairs(n: int) -> tuple[int, int]:
    """Find the row by binary search for a product of two distinct primes."""
    totals = moments(n)
    low, high = isqrt(n) + 1, n // 2
    while low <= high:
        row = (low + high) // 2
        direction = totals.compare_row(n, row)
        if direction == 0:
            q, rem = divmod(n, row)
            if rem == 0 and 1 < q < row and totals.v == 2*(1 + q**3):
                return row, q
            break
        if direction > 0:
            low = row + 1
        else:
            high = row - 1
    raise ValueError("no verified distinct-prime row under the semiprime promise")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="small product of distinct primes")
    print(getPairs(parser.parse_args().n))
