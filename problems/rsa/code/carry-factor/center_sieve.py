"""Polynomial-work center search for products of two odd primes, on the promise in README.md."""
from argparse import ArgumentParser
from bisect import bisect_left
from itertools import product
from math import gcd, isqrt, prod

from previous_selector import factor_from_product as previous_factor


DEFAULT_KEYS = (1, 15, 35, 63)


def ceil_root(x):
    return isqrt(x - 1) + 1 if x else 0


def local_roles(x, prime):
    """Possible roles of this prime if it divides the half-gap or half-sum."""
    if x % prime == 0:
        return ()
    if prime == 2:
        return ("gap",) if x % 4 == 1 else ("sum",)
    choices = []
    if pow(x, (prime - 1) // 2, prime) == 1:
        choices.append("gap")
    if pow(-x, (prime - 1) // 2, prime) == 1:
        choices.append("sum")
    return tuple(choices)


def check_bases(primes):
    if len(set(primes)) != len(primes) or any(
        p < 2 or any(p % d == 0 for d in range(2,isqrt(p)+1)) for p in primes
    ):
        raise ValueError("the bases must be distinct primes")


def power_table(base, width):
    values = [1]
    while values[-1] < width:
        values.append(base * values[-1])
    return values


def digit_layers(x, prime, levels):
    """All roots of x modulo prime^e for e from zero to levels, with x a unit."""
    layers = [(0,)]
    roots, modulus = (0,), 1
    for _ in range(levels):
        next_modulus = modulus * prime
        lifted = []
        for residue in roots:
            for digit in range(prime):
                candidate = residue + digit * modulus
                if (candidate**2 - x) % next_modulus == 0:
                    lifted.append(candidate)
        roots = tuple(lifted)
        layers.append(roots)
        modulus = next_modulus
    return layers


def frontier(tables, width):
    """Exponentwise minimal vectors with product >= width. Width is positive."""
    if not tables:
        if width == 1:
            yield ()
        return
    bounds = [range(bisect_left(t, width) + 1) for t in tables[:-1]]
    for prefix in product(*bounds):
        size = prod(table[e] for table, e in zip(tables, prefix))
        last = bisect_left(tables[-1], (width + size - 1) // size)
        vector = (*prefix, last)
        size *= tables[-1][last]
        if all(e == 0 or size // table[1] < width for table, e in zip(tables, vector)):
            yield vector


def join_roots(entries):
    roots, size = (0,), 1
    for modulus, values in entries:
        if not values:
            return (), 1
        if modulus == 1:
            continue
        inverse = pow(size, -1, modulus)
        roots = tuple(x + size * ((y - x) * inverse % modulus)
                      for x in roots for y in values)
        size *= modulus
    return roots, size


def widths_for(width, shells):
    if not shells:
        return [width]
    values = [1]
    while values[-1] < width:
        values.append(min(width, 4 * values[-1]))
    return values


def proposed_values(n, k=1, primes=(2, 3), shells=True, coordinate="sum"):
    """Generate (value, half-gap divisor, half-sum divisor) using only public parameters."""
    if n < 1 or k < 1 or n % 2 == 0 or k % 2 == 0:
        raise ValueError("the product and multiplier must be positive odd integers")
    check_bases(primes)
    x = k * n
    if coordinate == "sum":
        low, high, target = ceil_root(x), isqrt(9 * x // 8), x
    elif coordinate == "gap":
        low, high, target = 0, isqrt(x // 8), -x
    else:
        raise ValueError("coordinate must be sum or gap")
    if high < low:
        return
    width = high - low + 1
    allowed = [(ell, local_roles(x, ell)) for ell in primes]
    allowed = [(ell, roles) for ell, roles in allowed if roles]
    work = []
    for roles in product(*(rr for _, rr in allowed)):
        assignment = [(ell, role) for (ell, _), role in zip(allowed, roles)]
        tables = [power_table(ell**2 if role != coordinate else ell, width)
                  for ell, role in assignment]
        root_tables = [digit_layers(target, ell, 2*(len(t)-1))[::2] if role != coordinate else None
                       for (ell, role), t in zip(assignment, tables)]
        work.append((assignment, tables, root_tables))
    before = 0
    for span in widths_for(width, shells):
        start, end = low + before, low + span - 1
        for assignment, tables, root_tables in work:
            for vector in frontier(tables, span):
                entries, u, v = [], 1, 1
                for (ell, role), e, t, roots in zip(assignment, vector, tables, root_tables):
                    entries.append((t[e], (0,) if roots is None else roots[e]))
                    if role == "gap":
                        u *= ell ** e
                    else:
                        v *= ell ** e
                residues, step = join_roots(entries)
                for residue in residues:
                    center = start + (residue - start) % step
                    if center <= end:
                        yield center, u, v
        before = span


def center_factor(n, k, center):
    delta = center * center - k * n
    if delta < 0:
        return None
    gap = isqrt(delta)
    if gap * gap == delta:
        g = gcd(center + gap, n)
        if 1 < g < n:
            return tuple(sorted((g, n // g)))
    return None


def from_coordinate(n, k, value, coordinate):
    if coordinate == "sum":
        return center_factor(n, k, value)
    square = k*n + value*value
    h = isqrt(square)
    if h*h == square:
        g = gcd(h+value, n)
        if 1 < g < n:
            return tuple(sorted((g,n//g)))
    return None


def factor_residues(n, threshold, primes=(2,3)):
    """List (modulus, residue) for the larger prime under the signed-product promise."""
    if threshold < 1:
        raise ValueError("threshold must be positive")
    check_bases(primes)
    eligible = [(ell, local_roles(n, ell)) for ell in primes]
    eligible = [(ell, roles) for ell, roles in eligible if roles]
    tables = [power_table(ell, threshold) for ell, _ in eligible]
    for signs in product(*(roles for _, roles in eligible)):
        layers = [digit_layers(n if role == "gap" else -n, ell, len(t)-1)
                  for (ell,_),role,t in zip(eligible,signs,tables)]
        for vector in frontier(tables, threshold):
            roots, modulus = join_roots([(t[e], rs[e]) for t,rs,e in zip(tables,layers,vector)])
            for residue in roots:
                yield modulus, residue


def factor(n, keys=DEFAULT_KEYS, primes=(2, 3), shells=True, coordinates=("sum","gap")):
    """Public partial factorer. Every returned pair is exact. None means the search missed."""
    if n < 4:
        return None
    if n % 2 == 0:
        return (2, n // 2)
    z = isqrt(n)
    if z * z == n:
        return z, z
    for k in keys:
        if k < 1 or k % 2 == 0:
            raise ValueError("multipliers must be positive odd integers")
        g = gcd(n, k)
        if 1 < g < n:
            return tuple(sorted((g, n // g)))
        for coordinate in coordinates:
            seen = set()
            for value, _, _ in proposed_values(n, k, primes, shells, coordinate):
                if value not in seen:
                    seen.add(value)
                    result = from_coordinate(n, k, value, coordinate)
                    if result is not None:
                        return result
    return None


def combined_factor(n):
    return factor(n) or previous_factor(n)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int)
    parser.add_argument("--full-window", action="store_true", help="use just the full-width frontier")
    parser.add_argument("--modular-only", action="store_true", help="use only the two modular coordinates")
    args = parser.parse_args()
    if args.full_window or args.modular_only:
        print(factor(args.N, shells=not args.full_window))
    else:
        print(combined_factor(args.N))
