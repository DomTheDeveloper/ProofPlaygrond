"""Public candidate generator and factorer from Semiprime-Directions-Lean (28 November 2026)."""


from itertools import combinations
from math import gcd, isqrt


def ceiling_root(x):
    return isqrt(x - 1) + 1 if x else 0


SIEVE_MODS = (64, 3, 5, 7, 11)


SQUARE_RESIDUES = {m: {j*j % m for j in range(m)} for m in SIEVE_MODS}


def survives_sieve(n, k):
    u = ceiling_root(4 * k * n)
    delta = u * u - 4 * k * n
    return all(delta % m in SQUARE_RESIDUES[m] for m in SIEVE_MODS)


def inspect_multiplier(n, k):
    """Return (nontrivial divisor, primitive direction sign) on the semiprime promise.

    A missing sign means that the multiplier split the product outside the strict
    direction criterion. Both return values are None for an unsuccessful test.
    """
    if not 0 < k < n:
        return None, None
    center = ceiling_root(4 * k * n)
    discriminant = center * center - 4 * k * n
    gap = isqrt(discriminant)
    if gap * gap != discriminant:
        return None, None
    x, y = (center - gap) // 2, (center + gap) // 2
    divisor = gcd(y, n)
    if not 1 < divisor < n:
        return None, None
    q, p = sorted((divisor, n // divisor))
    limit = isqrt(q) + 1
    for aq, dp in ((x, y), (y, x)):
        if aq % q or dp % p:
            continue
        a, d = aq // q, dp // p
        error = a * q - d * p
        if 1 <= d <= limit and gcd(a, d) == 1 and limit * abs(error) < q:
            return divisor, (error > 0) - (error < 0)
    return divisor, None


def sparse_keys(n):
    """All positive integers below the public balanced bound having at most two set bits."""
    maximum = min(n - 1, 8 * isqrt(n) + 8)
    powers = [1 << j for j in range(maximum.bit_length())]
    return {k for k in powers if k <= maximum} | {
        x + y for x, y in combinations(powers, 2) if x + y <= maximum
    }


def approximant_keys(x, y, cap):
    """Principal convergents of x/y up to cap and the final intermediate fraction."""
    a0, a1, d0, d1 = 0, 1, 1, 0
    while y:
        quotient, remainder = divmod(x, y)
        a, d = quotient * a1 + a0, quotient * d1 + d0
        if d > cap:
            if d1:
                t = (cap - d0) // d1
                if t > 0:
                    yield (t * a1 + a0) * (t * d1 + d0)
            return
        if a and d:
            yield a * d
        a0, a1, d0, d1 = a1, a, d1, d
        x, y = y, remainder


def exponent_residue(x, precision):
    """Signed base-five exponent modulo 2^(precision-2), verified one bit at a time."""
    modulus = 1 << precision
    unit = (x if x % 4 == 1 else -x) % modulus
    exponent = 0
    for j in range(precision - 2):
        test_mod = 1 << (j + 3)
        if pow(5, exponent, test_mod) != unit % test_mod:
            exponent += 1 << j
    assert pow(5, exponent, modulus) == unit
    return exponent


def carry_checkpoints(t, exponent_bits):
    # For a uniform A and B=t-A, P(carry into j)=(2^j-1-(t mod 2^j))/2^j.
    checks = []
    for j in range(max(1, (exponent_bits + 3) // 4), exponent_bits):
        total = 1 << j
        no_carry = (t % total) + 1
        carry = total - no_carry
        forecast = ((t >> j) & 1) ^ int(carry > no_carry)
        margin = abs(no_carry - carry) << (exponent_bits - j)
        checks.append((margin, j, forecast))
    return sorted(checks, reverse=True)[:4]


def carry_score(t, a, exponent_bits, checks):
    b = (t - a) % (1 << exponent_bits)
    word = a ^ b
    return sum(margin for margin, j, value in checks if (word >> j) & 1 == value)


def projected_keys(n):
    """Equal factor-length promise. Anchors, congruence lifts and continued fractions use only n."""
    width = (n.bit_length() + 1) // 2
    lo, hi = ceiling_root(n), (1 << width) - 1
    middle = (lo + hi) // 2
    positions = {lo, middle, hi}
    for j in range(width):
        positions.update((middle - (1 << j), middle + (1 << j)))
    precision = max(4, width // 2)
    exponent_bits = precision - 2
    t = exponent_residue(n, precision)
    checks = carry_checkpoints(t, exponent_bits)
    priorities = {}
    for x0 in sorted(positions):
        x = x0 | 1
        if not lo <= x <= hi:
            continue
        weight = carry_score(t, exponent_residue(x, precision), exponent_bits, checks)
        for depth in sorted({0, width // 4, width // 2, width - 1}):
            modulus = 1 << depth
            residue = n * pow(x, -1, modulus) % modulus if modulus > 1 else 0
            # Nearest integer to n/x in the required residue class. Midpoint ties round upward.
            j = (2 * (n - residue * x) + modulus * x) // (2 * modulus * x)
            y = residue + j * modulus
            if (1 << (width - 1)) <= y <= x < 2 * y:
                for k in approximant_keys(x, y, isqrt(y) + 1):
                    if 0 < k < n:
                        priorities[k] = max(priorities.get(k, -1), weight)
    return priorities


def first_split(n, candidates):
    """Try the proposed multipliers using public data and return a sorted factor pair or None."""
    for k in candidates:
        if survives_sieve(n, k):
            factor, _ = inspect_multiplier(n, k)
            if factor is not None:
                return tuple(sorted((factor, n // factor)))
    return None


def factor_from_product(n):
    """Polynomial-work partial solver with the same union of candidates used in the panels."""
    if n < 4:
        return None
    if n % 2 == 0:
        return 2, n // 2
    root = isqrt(n)
    if root * root == n:
        return root, root
    candidates = sparse_keys(n) | set(projected_keys(n))
    return first_split(n, sorted(candidates))
