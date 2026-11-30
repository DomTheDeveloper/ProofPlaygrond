"""Exact local factor-sum and factor-gap charts, and packed windows of possible sums."""
from functools import lru_cache

ATLAS_PRIMES = (3, 5, 7, 11, 13, 17, 19)


@lru_cache(maxsize=64)
def square_table(modulus):
    """Membership bytes and squares of 0 through floor(modulus/2)."""
    if modulus < 2:
        raise ValueError("the modulus must be at least two")
    half = tuple(x * x % modulus for x in range(modulus // 2 + 1))
    flags = bytearray(modulus)
    for square in half:
        flags[square] = 1
    return bytes(flags), half


def packed_squares(modulus):
    """Bit j of the little-endian payload is 1 exactly when j is a square."""
    flags, _ = square_table(modulus)
    bits = sum(1 << j for j, allowed in enumerate(flags) if allowed)
    return bits.to_bytes((modulus + 7) // 8, "little")


def positions(modulus, shift):
    """Increasing t modulo m such that t*t-shift is a square modulo m."""
    flags, half = square_table(modulus)
    left = [t for t, square in enumerate(half) if flags[(square - shift) % modulus]]
    return tuple(left + [modulus - t for t in reversed(left) if 0 < 2 * t < modulus])


@lru_cache(maxsize=sum(ATLAS_PRIMES))
def _atlas_sums(ell, r):
    return positions(ell, 4 * r)


def sum_residues(n, ell):
    """All sums modulo an odd prime of a pair with product n. Also handles ell=2."""
    if ell == 2:
        return (0,) if n % 2 else (0, 1)
    if ell < 3 or ell % 2 == 0:
        raise ValueError("expected 2 or an odd modulus")
    r = n % ell
    if ell in ATLAS_PRIMES:
        return _atlas_sums(ell, r)
    return positions(ell, 4 * r)


@lru_cache(maxsize=len(ATLAS_PRIMES))
def normalized_square_shapes(ell):
    """The two possible shapes of (p+q)^2/N for nonzero N modulo an odd prime."""
    flags, _ = square_table(ell)
    shapes = []
    for square_class in (0, 1):
        shapes.append(tuple(z for z in range(ell)
                            if (z == 0 or flags[z] == square_class)
                            and ((z - 4) % ell == 0 or flags[(z - 4) % ell] == square_class)))
    return tuple(shapes)


def sum_square_residues(n, ell):
    """Scale one of the two templates by r. This needs no square root or division."""
    r = n % ell
    flags, _ = square_table(ell)
    if r == 0:
        return [x for x in range(ell) if flags[x]]
    shape = normalized_square_shapes(ell)[flags[r]]
    marks = bytearray(ell)
    for z in shape:
        marks[(r * z) % ell] = 1
    return [x for x in range(ell) if marks[x]]


def local_charts(n):
    """Public modular projections. Each row describes all local factor pairs."""
    charts = {}
    for ell in ATLAS_PRIMES:
        r = n % ell
        sums = sum_residues(r, ell)
        chart = {
            "product_residue": r,
            "sum_residues": list(sums),
            "gap_residues": list(sum_residues(-r, ell)),
            "sum_square_residues": sum_square_residues(r, ell),
        }
        if r == 0 and n > ell:
            # N = ell*t. A second digit in base ell gives t modulo ell.
            digit = (n % (ell*ell)) // ell
            if digit:
                chart["exact_under_distinct_prime_promise"] = {
                    "sum_residue": digit, "sum_square_residue": digit*digit % ell,
                    "gap_residue": digit if n > ell*ell else -digit % ell,
                }
        charts[str(ell)] = chart
    return charts


class SumWindowIndex:
    """Store one short periodic bit mask per local product residue."""
    def __init__(self, width=256):
        if width < 1:
            raise ValueError("width must be positive")
        self.width = width
        tables = []
        for ell in ATLAS_PRIMES:
            # Even a block starting at phase ell-1 needs only width+ell-1 bits.
            repeats = (width + 2*ell - 2) // ell
            tile = ((1 << (ell * repeats)) - 1) // ((1 << ell) - 1)
            rows = []
            for r in range(ell):
                base = sum(1 << i for i in positions(ell, r))
                rows.append(base * tile)
            tables.append((ell, (ell + 1) // 2, tuple(rows)))
        self.tables = tuple(tables)

    def prepare(self, n):
        """Select rows once per public product."""
        return tuple((ell, inv2, rows[n % ell]) for ell, inv2, rows in self.tables)

    def block(self, selected, first_sum, count):
        """Bit j admits first_sum+2*j. The returned integer has at most count bits."""
        if not 0 <= count <= self.width:
            raise ValueError("count exceeds the built window")
        mask = (1 << count) - 1
        for ell, inv2, tiled in selected:
            phase = (first_sum % ell) * inv2 % ell
            mask &= tiled >> phase
        return mask


@lru_cache(maxsize=1)
def default_windows():
    return SumWindowIndex()


def candidate_sums(n, low, high, index=None):
    """Stream the locally possible sums in an inclusive interval under the distinct-prime promise."""
    if low > high:
        raise ValueError("low exceeds high")
    if n < 2:
        raise ValueError("expected N >= 2")
    index = default_windows() if index is None else index
    selected = index.prepare(n)
    sum_parity = 1 - n % 2
    first = low if low % 2 == sum_parity else low + 1
    while first <= high:
        count = min(index.width, 1 + (high - first) // 2)
        mask = index.block(selected, first, count)
        while mask:
            bit = mask & -mask
            yield first + 2 * (bit.bit_length() - 1)
            mask ^= bit
        first += 2 * count
