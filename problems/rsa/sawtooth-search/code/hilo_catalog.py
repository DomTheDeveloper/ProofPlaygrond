"""Sawtooth Binary Search: mathematical reference implementations.

Contract: n is a product of two distinct primes p > q. The numerical pivot
r is an integer. Exact methods compare p with r. Inputs with other
factorizations are outside the contract. Examples target small integers.
Run "python hilo_catalog.py" for worked comparisons, or add --verify to
repeat the exhaustive small-pivot audit. Requires SymPy (and its mpmath dependency).
Names in this file are descriptive; see the report for archived names.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import comb, cos, gcd, isqrt, log, pi, sin

from sympy import Matrix, Poly, Symbol, factorint, isprime, jacobi_symbol
from sympy import nextprime, prevprime, prime, primepi, primerange, sqrt_mod

HIGHER = "HIGHER"
LOWER = "LOWER"
FOUND = "FOUND"
UNRESOLVED = "UNRESOLVED"


def compare_values(value, pivot):
    if value == pivot:
        return FOUND
    return HIGHER if value > pivot else LOWER


def _easy(n, r):
    """Bounds and equality under the distinct-semiprime promise."""
    if n < 6:
        raise ValueError("Expected a product of distinct primes")
    if n % 2 == 0:
        return compare_values(n // 2, r)
    if r <= isqrt(n):
        return HIGHER
    if r > n // 3:
        return LOWER
    if n % r == 0:
        return FOUND
    if r == isqrt(n) + 1:
        return HIGHER
    return None


def hilo_mock(r, known_p):
    """Training only. The true larger factor is a supplied label."""
    return compare_values(known_p, r)


def from_divisor(n, r, d):
    """Accept a proper divisor; either prime determines the larger one."""
    if not (1 < d < n and n % d == 0):
        raise ValueError("A proper divisor is required")
    return compare_values(max(d, n // d), r)


def hilo_factor(n, r):
    """General factoring backend followed by comparison."""
    return from_divisor(n, r, min(factorint(n)))


def hilo_slow(n, r):
    """Equivalent to the published prime-row loop on its input contract."""
    answer = _easy(n, r)
    if answer:
        return answer
    for d in primerange(2, n // r + 1):
        if gcd(n, d) > 1:
            return HIGHER
    return LOWER


hilo = hilo_slow


def hilo_fast(n, r):
    """Project placeholder for a fast, exact, general public comparator."""
    raise NotImplementedError("No such implementation in the audited record")


def index_from_prime_ranks(a, b):
    """One-based index of the product of primes of ranks a > b >= 1."""
    return (a - 1) * (a - 2) // 2 + b


def row_index(p, q):
    return index_from_prime_ranks(int(primepi(p)), int(primepi(q)))


def row_from_index(i):
    """Local one-based convention with 6 at i=1."""
    if i < 1:
        raise ValueError("Indices start at one")
    t = (1 + isqrt(8 * i - 7)) // 2
    return int(prime(t + 1))


def sawtooth_trace(n, compare=hilo_slow):
    """Actual prime-row medians, matching the small-input archived convention."""
    if n % 2 == 0:
        return (n // 2, 2), []
    rows = [p for p in primerange(3, n // 3 + 1) if p * prevprime(p) >= n]
    low, high, steps = 0, len(rows) - 1, []
    while low <= high:
        mid = (low + high) // 2
        r = rows[mid]
        direction = compare(n, r)
        steps.append((r, direction))
        if direction == FOUND:
            if n % r or n // r >= r or not isprime(n // r):
                raise ValueError("The comparator proposed an invalid vertex")
            return (r, n // r), steps
        if direction == HIGHER:
            low = mid + 1
        elif direction == LOWER:
            high = mid - 1
        elif direction == UNRESOLVED:
            return None, steps
        else:
            raise ValueError("The search requires a certified direction")
    raise ValueError("No vertex in the retained rows")


def saved_table(row_cap):
    """Inverse dictionary for every product on rows with p <= row_cap."""
    primes = list(primerange(2, row_cap + 1))
    return {p * q: p for j, p in enumerate(primes) for q in primes[:j]}


def hilo_saved(n, r, rows_by_product):
    return compare_values(rows_by_product[n], r) if n in rows_by_product else UNRESOLVED


def range_gcd(n, values):
    """Readable scalar product. Archived versions also use multipoint evaluation."""
    product = 1
    for d in values:
        product = product * d % n
    return gcd(n, product)


def hilo_row_product(n, r):
    """Membership in the complete lower half of prime rows."""
    answer = _easy(n, r)
    if answer:
        return answer
    g = range_gcd(n, primerange(isqrt(n) + 1, r))
    return LOWER if g > 1 else HIGHER


def hilo_cofactor_product(n, r, *, shorter_side=True):
    """Scan a complete prefix or its shorter complement on the small-factor axis."""
    answer = _easy(n, r)
    if answer:
        return answer
    c, top = n // r, isqrt(n)
    if shorter_side and top - c < c - 1:
        g = range_gcd(n, range(c + 1, top + 1))
        # The complement can contain a multiple of q even when q is in the prefix.
        return from_divisor(n, r, g) if g > 1 else HIGHER
    g = range_gcd(n, range(2, c + 1))
    return HIGHER if g > 1 else LOWER


def hilo_floor_jumps(n, r):
    """Each floor difference is the indicator that d divides n."""
    answer = _easy(n, r)
    if answer:
        return answer
    for d in primerange(2, n // r + 1):
        if n // d != (n - 1) // d:
            return HIGHER
    return LOWER


def hilo_prefix_count(n, r):
    """Number of oriented factor-pair completions with p in the left child."""
    answer = _easy(n, r)
    if answer:
        return answer
    count = sum(n % x == 0 for x in range(isqrt(n) + 1, r))
    return LOWER if count else HIGHER


def hilo_bounds(n, r, low, high):
    """The caller must have established low <= p <= high."""
    if low > high:
        raise ValueError("Inconsistent supplied bounds")
    answer = _easy(n, r)
    if answer:
        return answer
    if r <= low:
        return HIGHER
    if r >= high:
        return LOWER
    return UNRESOLVED


def first_tip(n):
    u = int(prevprime(isqrt(n) + 1))
    v = int(nextprime(u))
    return v if u * v >= n else int(nextprime(v))


def hilo_tip(n, r):
    """Monotone tip heights certify an endpoint or a one-sided bound."""
    answer = _easy(n, r)
    if answer:
        return answer
    p0 = first_tip(n)
    if n % p0 == 0:
        return from_divisor(n, r, p0)
    return hilo_bounds(n, r, int(nextprime(p0)), n // 3)


def guess_tip(n, row_prime):
    """Heuristic if used to force an answer. Equality is an actual tip hit."""
    height = row_prime * int(prevprime(row_prime))
    if height == n:
        return FOUND
    return "GUESS_HIGHER" if n > height else "GUESS_LOWER"


def crossing(n, row_prime):
    """Return the bracketing prime columns and fractional offset on the rising edge."""
    q = int(prevprime(n // row_prime + 1)) if n // row_prime >= 2 else 0
    if q < 2 or q >= row_prime:
        return None
    gap = n - row_prime * q
    if not gap:
        return q, q, Fraction(0)
    after = int(nextprime(q))
    if after >= row_prime:
        return None
    return q, after, Fraction(gap, row_prime * (after - q))


def hilo_grid(n, r, *, two_ended=False, max_rows=None):
    """g2/g3-style quotient jumps. Visits prime rows until certified or capped."""
    answer = _easy(n, r)
    if answer:
        return answer
    p, qmin, steps = first_tip(n), 3, 0
    while p * qmin <= n and (max_rows is None or steps < max_rows):
        if p > r:
            return HIGHER
        q = int(prevprime(n // p + 1))
        if p * q == n:
            return from_divisor(n, r, p)
        p = int(nextprime((n - 1) // q))
        if two_ended:
            top = int(prevprime(n // qmin + 1))
            if top < r:
                return LOWER
            if top * qmin == n:
                return from_divisor(n, r, top)
            qmin = int(nextprime((n - 1) // top))
        steps += 1
    return UNRESOLVED


def hilo_gap_mask(n, r):
    """Erase rows whose reciprocal lies strictly between adjacent prime columns."""
    answer = _easy(n, r)
    if answer:
        return answer
    for p in primerange(first_tip(n), n // 3 + 1):
        q = int(prevprime(n // p + 1))
        if q < p and p * q == n:
            return compare_values(p, r)
    raise ValueError("Input lacks a distinct-prime vertex")


def hilo_min_remainder(n, r):
    """Minimize n*(n mod d)+d^2; the unique minimizer is the smaller prime."""
    q = min(range(2, isqrt(n) + 1), key=lambda d: n * (n % d) + d * d)
    return from_divisor(n, r, q)


def hilo_index_jump(n, r):
    """g_fast in prime_sawtooth.py: subtract two sums of global vertex indices."""
    def total(h):
        value = 0
        for b, q in enumerate(primerange(2, isqrt(h) + 1), start=1):
            m = int(primepi(h // q))
            value += comb(m, 3) - comb(b, 3) + b * (m - b)
        return value
    return compare_values(row_from_index(total(n) - total(n - 1)), r)


def hilo_weighted_prime_jump(n, r):
    """Weight by the smaller prime instead of its triangular address."""
    def total(h):
        return sum(q * (int(primepi(h // q)) - int(primepi(q)))
                   for q in primerange(2, isqrt(h) + 1))
    return from_divisor(n, r, total(n) - total(n - 1))


def hilo_from_sum(n, r, s):
    """Direction from a previously established exact sum s=p+q."""
    answer = _easy(n, r)
    if answer:
        return answer
    return compare_values(r * s, r * r + n)


def hilo_lattice_count(n, r):
    """Unweighted coordinates with weight x; group equal floor quotients."""
    def weighted_area(h):
        total, low = 0, 1
        while low <= h:
            quotient = h // low
            high = h // quotient
            total += quotient * ((low + high) * (high - low + 1) // 2)
            low = high + 1
        return total
    s = weighted_area(n) - weighted_area(n - 1) - n - 1
    return hilo_from_sum(n, r, s)


def hilo_theta(n, r):
    """Jacobi four-square coefficient. Packed integer grows with n itself."""
    k = isqrt(n)
    width = ((2 * k + 1) ** 4).bit_length()
    mask = (1 << width) - 1
    packed = 1 + sum(2 << (width * i * i) for i in range(1, k + 1))
    count = (packed ** 4 >> (width * n)) & mask
    return hilo_from_sum(n, r, count // 8 - n - 1)


def _lower_centers(n, r):
    start = isqrt(n) + 1
    x = r - 1
    return start, (x * x + n) // (2 * x)


def _center_factor(n, h):
    delta = h * h - n
    if delta < 0:
        return None
    y = isqrt(delta)
    return h - y if y * y == delta and h - y > 1 else None


def hilo_sum_scan(n, r, *, budget=None, wheel=()):
    """Every feasible lower-side half-sum is tested unless the budget runs out."""
    answer = _easy(n, r)
    if answer:
        return answer
    start, stop = _lower_centers(n, r)
    end = stop if budget is None else min(stop, start + max(0, budget) - 1)
    squares = [(m, {j*j % m for j in range(m)}) for m in wheel]
    for h in range(start, end + 1):
        if all((h * h - n) % m in residues for m, residues in squares):
            if _center_factor(n, h) is not None:
                return LOWER
    return HIGHER if end >= stop else UNRESOLVED


def hilo_gap_scan(n, r):
    """Use p-q in place of p+q. Complete lower-side search, odd n."""
    answer = _easy(n, r)
    if answer:
        return answer
    x = r - 1
    stop = (x * x - n) // x
    for gap in range(0, stop + 1, 2):
        y = isqrt(gap * gap + 4 * n)
        if y * y == gap * gap + 4 * n:
            return LOWER
    return HIGHER


def hilo_modular_sum(n, r, *, base=2, budget=None):
    """Baby-step/giant-step for possible half-sums, followed by a square check."""
    answer = _easy(n, r)
    if answer:
        return answer
    g = gcd(base, n)
    if g != 1:
        return from_divisor(n, r, g) if g != n else UNRESOLVED
    start, stop = _lower_centers(n, r)
    end = stop if budget is None else min(stop, start + max(0, budget) - 1)
    if start <= end:
        size = isqrt(end - start + 1) + 1
        baby = defaultdict(list)
        value = 1
        for j in range(size):
            baby[value].append(j)
            value = value * base % n
        stride = pow(base, -size, n)
        target = pow(base, (n + 1)//2 - start, n)
        for block in range(start, end + 1, size):
            for j in baby.get(target, ()):
                if block + j <= end and _center_factor(n, block + j) is not None:
                    return LOWER
            target = target * stride % n
    return HIGHER if end >= stop else UNRESOLVED


def hilo_weighted_square(n, r, weights=((1, 1),), levels=16):
    """Probe rational tangents. A hit is a witness; bounded misses abstain."""
    answer = _easy(n, r)
    if answer:
        return answer
    for a, b in weights:
        if min(a, b) < 1:
            raise ValueError("Positive integer weights required")
        m = 4 * a * b * n
        start = isqrt(m - 1) + 1
        for s in range(start, start + levels):
            y = isqrt(s * s - m)
            if y * y == s * s - m:
                for candidate in (s - y, s + y):
                    g = gcd(n, candidate)
                    if 1 < g < n:
                        return from_divisor(n, r, g)
    return UNRESOLVED


@dataclass(frozen=True)
class Window:
    complete: bool
    divisor: int | None = None


def lll_window(n, lo, hi, m=2):
    """Certified small-root test in [lo,hi] on the larger-factor axis."""
    if not isqrt(n) < lo <= hi < n or m < 1:
        raise ValueError("Expected an upper-factor interval and m >= 1")
    if lo == hi:
        return Window(True, lo if n % lo == 0 else None)
    center, radius = (lo + hi) // 2, (hi - lo + 1) // 2
    z = Symbol("z")
    powers = [radius ** j for j in range(2 * m)]
    rows = []
    for i in range(2 * m):
        t = min(i, m)
        poly = Poly(n ** (m - t) * z ** (i - t) * (center + z) ** t, z)
        rows.append([int(poly.nth(j)) * s for j, s in enumerate(powers)])
    reduced = Matrix(rows).lll()
    for row in reduced.tolist():
        if sum(abs(c) for c in row) >= lo ** m:
            continue
        poly = Poly(sum((c // scale) * z ** j for j, (c, scale)
                        in enumerate(zip(row, powers))), z)
        for root in poly.ground_roots():
            if root.is_Integer:
                d = center + int(root)
                if lo <= d <= hi and n % d == 0:
                    return Window(True, d)
        return Window(True)
    return Window(False)


def hiary_window(n, lo, hi):
    """Continued-fraction local quadratic with an integer error-bound check."""
    if not isqrt(n) < lo <= hi < n:
        raise ValueError("Expected an upper-factor interval")
    if lo == hi:
        return Window(True, lo if n % lo == 0 else None)
    x, h = (lo + hi) // 2, (hi - lo + 1) // 2
    slope = Fraction(n, x * x).limit_denominator(4 * h)
    b, q = slope.numerator, slope.denominator
    a = (2*q*n + x) // (2*x)
    e0, e1 = q*n - a*x, q*n - b*x*x
    bound = abs(e0)*x*(x-h) + abs(e1)*h*(x-h) + q*n*h*h
    if x <= h or bound >= x*x*(x-h):
        return Window(False)
    z = Symbol("z")
    poly = Poly(b*z*z + (b*x-a)*z + e0, z)
    if poly.is_zero:
        return Window(False)
    for root in poly.ground_roots():
        if root.is_Integer:
            d = x + int(root)
            if lo <= d <= hi and n % d == 0:
                return Window(True, d)
    return Window(True)


def hilo_windows(n, r, test=lll_window, *, width=8, max_windows=4):
    """Exhaust the shorter side with verifiable windows. Never prune on a local miss."""
    if width < 1 or max_windows < 0:
        raise ValueError("Expected positive width and a nonnegative limit")
    answer = _easy(n, r)
    if answer:
        return answer
    low, high = isqrt(n) + 1, n // 3
    left = r - low <= high - r
    first, last = (low, r - 1) if left else (r + 1, high)
    for index, a in enumerate(range(first, last + 1, width)):
        if index >= max_windows:
            return UNRESOLVED
        checked = test(n, a, min(last, a + width - 1))
        if checked.divisor is not None:
            return from_divisor(n, r, checked.divisor)
        if not checked.complete:
            return UNRESOLVED
    return HIGHER if left else LOWER


def hilo_residue_sieve(n, r, modulus=15, allowed_rows=None, bounds=None):
    """An empty reciprocal residue cell certifies a side. Nonempty cells may be decoys."""
    answer = _easy(n, r)
    if answer:
        return answer
    if modulus < 2 or gcd(n, modulus) != 1:
        raise ValueError("Use a modulus coprime to n")
    low, high = bounds or (isqrt(n) + 1, n // 3)
    bound_answer = hilo_bounds(n, r, low, high)
    if bound_answer != UNRESOLVED:
        return bound_answer
    def possible(a, b):
        a, b = max(a, low), min(b, high)
        if a > b:
            return False
        small = {q % modulus for q in primerange((n + b - 1)//b, n//a + 1)}
        for row in primerange(a, b + 1):
            x = row % modulus
            if gcd(x, modulus) != 1 or (allowed_rows is not None and x not in allowed_rows):
                continue
            if n * pow(x, -1, modulus) % modulus in small:
                return True
        return False
    if not possible(low, r - 1):
        return HIGHER
    if not possible(r + 1, high):
        return LOWER
    return UNRESOLVED


def hilo_character_parity(n, r, factor_bits):
    """Exact on the promise that both odd primes have the supplied bit length."""
    answer = _easy(n, r)
    if answer:
        return answer
    low, high = isqrt(n) + 1, (1 << factor_bits) - 1
    answer = hilo_bounds(n, r, low, high)
    if answer != UNRESOLVED:
        return answer
    odd = range(low | 1, r, 2)
    char_sum = sum(int(jacobi_symbol(4 * n, u)) for u in odd)
    return LOWER if (len(odd) - char_sum) % 2 else HIGHER


def hilo_pascal_signed(n, r):
    """General dyadic guard avoids later returns to the initial residue."""
    answer = _easy(n, r)
    if answer:
        return answer
    c = n // r
    def changed(k):
        return ((-1 if k % 2 else 1) * comb(n-1, k) - 1) % n != 0
    k = 1
    while k < c:
        if changed(k):
            return HIGHER
        k *= 2
    return HIGHER if changed(c) else LOWER


def hilo_pascal_entry(n, r, *, balanced=False):
    """Dyadic binomial gcds, or one entry given the promise p<2q."""
    s = isqrt(n)
    if balanced:
        return from_divisor(n, r, gcd(n, comb(isqrt(2*n), s)))
    k = 1
    while k <= s:
        g = gcd(n, comb(min(s, 2*k), k))
        if 1 < g < n:
            return from_divisor(n, r, g)
        k *= 2
    raise ValueError("Input lacks a distinct-prime pair")


def hilo_pascal_count(n, r):
    """Small-input direct count. Promise: q < p < 2q, both odd."""
    count = sum(comb(n, j) % n != 0 for j in range((n + 1)//2))
    b = 2 * count - 1
    q = (isqrt(b*b + 8*n) - b)//2
    return from_divisor(n, r, q)


def hilo_pascal_probes(n, r, shifts=(1, 2, 3), fold_degree=None):
    """Shifted Fermat gcds, or folded (X+a)^n-X^n-a mod (X^d-1,n)."""
    if fold_degree is not None and fold_degree < 1:
        raise ValueError("Use a positive fold degree")
    for a in shifts:
        if fold_degree is None:
            coeffs = [pow(a + 1, n, n) - pow(a, n, n) - 1]
        else:
            d = fold_degree
            def cyclic(u, v):
                out = [0] * d
                for i, x in enumerate(u):
                    for j, y in enumerate(v):
                        out[(i + j) % d] += x*y
                return [k % n for k in out]
            base, acc = [0]*d, [1] + [0]*(d-1)
            base[0] = a
            base[1 % d] += 1
            power = n
            while power:
                if power & 1:
                    acc = cyclic(acc, base)
                base = cyclic(base, base)
                power //= 2
            coeffs = acc
            coeffs[n % d] -= 1
            coeffs[0] -= a
        for c in coeffs:
            g = gcd(n, c)
            if 1 < g < n:
                return from_divisor(n, r, g)
    return UNRESOLVED


def hilo_from_divisor_sum(n, r, sigma):
    return hilo_from_sum(n, r, sigma - n - 1)


def hilo_from_totient(n, r, phi):
    return hilo_from_sum(n, r, n + 1 - phi)


def hilo_abundance(n, r, m, sigma_m, is_abundant):
    """Use a supplied verified sigma(m) and an abundance oracle for m*n."""
    answer = _easy(n, r)
    if answer:
        return answer
    threshold = n + 1 + r + (n+r-1)//r
    if gcd(m, n) != 1 or not ((threshold-1)*sigma_m <= 2*m*n < threshold*sigma_m):
        raise ValueError("Multiplier does not encode this threshold")
    return HIGHER if is_abundant(m * n) else LOWER


def hilo_idempotent_count(n, r):
    """Public finite count equivalent to (p+1)(q+1), expensive to enumerate."""
    count = sum(gcd(y, n) for y in range(n) if (y*y-y) % n == 0)
    return hilo_from_divisor_sum(n, r, count)


def hilo_from_ratio(n, r, ratio_low, ratio_high):
    """Require certified bounds on p/q; use Fractions for nonintegral endpoints."""
    answer = _easy(n, r)
    if answer:
        return answer
    cutoff = Fraction(r*r, n)
    if ratio_low > ratio_high:
        raise ValueError("Reversed ratio bounds")
    if ratio_low >= cutoff:
        return HIGHER
    if ratio_high <= cutoff:
        return LOWER
    return UNRESOLVED


def hilo_from_cofactor_band(n, r, q_low, q_high):
    """A supplied smaller-factor prefix, interval, or certified residue-cell bound."""
    if q_low <= 0 or q_low > q_high:
        raise ValueError("Invalid cofactor interval")
    return hilo_bounds(n, r, (n+q_high-1)//q_high, n//q_low)


def hilo_from_carry(n, r, carry_bit):
    """Require q < r, p < 2r, odd q, and the true radix-r carry bit."""
    answer = _easy(n, r)
    if answer:
        return answer
    if carry_bit not in (0, 1):
        raise ValueError("Expected one carry bit")
    return HIGHER if ((n//r) ^ carry_bit) & 1 else LOWER


def hilo_2adic_row(n, r):
    """Try half-sums or half-differences whose complementary square vanishes mod 2^w."""
    answer = _easy(n, r)
    if answer:
        return answer
    w = (n.bit_length() + 1)//2
    modulus, h0 = 1 << w, isqrt(n) + 1
    for a in sqrt_mod(n % modulus, modulus, all_roots=True):
        h = h0 + (int(a)-h0) % modulus
        q = _center_factor(n, h)
        if q is not None:
            return from_divisor(n, r, q)
    for b in sqrt_mod((-n) % modulus, modulus, all_roots=True):
        v = n + int(b)**2
        h = isqrt(v)
        if h*h == v and h-b > 1:
            return from_divisor(n, r, int(h-b))
    return UNRESOLVED


def hilo_from_mixed_root(n, r, x):
    """Pell, congruences of squares, and harmonic root decoders share this check."""
    if (x*x - 1) % n == 0:
        d = gcd(x - 1, n)
        if 1 < d < n:
            return from_divisor(n, r, d)
    return UNRESOLVED


def hilo_cf_denominators(n, r, multiplier=1, max_steps=100):
    """Small reference for productive quadratic-irrational denominators."""
    d = multiplier * n
    s = isqrt(d)
    if d == s*s:
        return UNRESOLVED
    shift, denom, digit = 0, 1, s
    for _ in range(max_steps):
        shift = denom * digit - shift
        denom = (d - shift*shift)//denom
        g = gcd(n, denom)
        if 1 < g < n:
            return from_divisor(n, r, g)
        digit = (s + shift)//denom
        if digit == 2*s:
            break
    return UNRESOLVED


def hilo_order_probe(n, r, base, exponent):
    """A proper gcd from a modular-order probe suffices; a miss has no sign."""
    g = gcd(pow(base, exponent, n) - 1, n)
    return from_divisor(n, r, g) if 1 < g < n else UNRESOLVED


def hilo_signed_interval(n, r, lower, upper):
    """Caller supplies an outward-certified interval for a score of sign(p-r)."""
    if lower > upper:
        raise ValueError("Reversed enclosure")
    answer = _easy(n, r)
    if answer:
        return answer
    if lower > 0:
        return HIGHER
    if upper < 0:
        return LOWER
    return UNRESOLVED


def rotated_score_from_pair(p, q, r):
    """Floating-point illustration using factor labels. Zero tolerance is not a proof."""
    return -4*sin(pi*log(p)/log(r))*sin(pi*log(q)/log(r))


def harmonic_from_pair(p, q, m):
    return 2 - 2*cos(2*pi*m*log(p/q)/log(p*q))


def harmonic_cutoff(n, r, m):
    """Usable on a verified increasing branch of the cosine transform."""
    return 2 - 2*cos(2*pi*m*(2*log(r)-log(n))/log(n))


def public_euler_score(n, r, decimal_places=40):
    """Small N-only numerical experiment using the full Hurwitz-zeta period; no certificate."""
    import mpmath as mp
    with mp.workdps(decimal_places):
        tau = 2*mp.pi/mp.log(r)
        s = mp.j*tau
        subtotal = mp.fsum(mp.zeta(s, mp.mpf(a)/n) for a in range(1, n+1) if gcd(a,n)==1)
        ratio = mp.power(n, -s) * subtotal / mp.zeta(s)
        return +mp.re(mp.exp(s*mp.log(n)/2)*ratio)


def salie_reading(n, k):
    """Small public Fourier sum, normalized by the quadratic Gauss sum, unit k."""
    import cmath
    if n % 2 == 0 or gcd(n, k) != 1:
        raise ValueError("Expected odd squarefree n and unit frequency")
    a = (k * pow(2, -1, n)) % n
    num = den = 0j
    for x in range(1, n):
        sign = int(jacobi_symbol(x, n))
        if sign:
            t = (a * (x + pow(x, -1, n))) % n
            num += sign * cmath.exp(2j*pi*t/n)
            den += sign * cmath.exp(2j*pi*x/n)
    # Scaling the unit frequency scales the local quadratic characters.
    return (int(jacobi_symbol(a, n)) * num / den).real


def hilo_from_weighted_score(n, r, a, b, value):
    """Given the actual a*p+b*q, with a>0 and b<=a (increasing above sqrt(n))."""
    if a <= 0 or b > a:
        raise ValueError("Weights must make the score increasing")
    answer = _easy(n, r)
    return answer or compare_values(r * value, a*r*r + b*n)


def guess_log_midpoint(n, r, low, high):
    """Median of a log-uniform size model on [low,high]."""
    return "GUESS_HIGHER" if low * high >= r*r else "GUESS_LOWER"


def guess_prime_population(n, r, low, high):
    """More primes on one side is a distributional score."""
    l = int(primepi(min(r-1, high))) - int(primepi(low-1)) if r > low else 0
    h = int(primepi(high)) - int(primepi(max(r, low-1))) if high > r else 0
    return "GUESS_HIGHER" if h > l else "GUESS_LOWER"


def guess_model(n, r, features, predict_high):
    """For a trained estimator. Never emits a direction accepted by sawtooth_trace."""
    return "GUESS_HIGHER" if predict_high(features(n, r)) else "GUESS_LOWER"


def nearest_column_error(n, r):
    """Signed vertical error to the nearest eligible prime-column vertex on row r."""
    k = n//r
    choices = []
    if k >= 2:
        choices.append(int(prevprime(min(k+1, r))))
    upper = int(nextprime(k))
    if upper < r:
        choices.append(upper)
    if not choices:
        raise ValueError("No eligible prime column")
    c = min(choices, key=lambda col: (abs(n-r*col), col))
    return c, n-r*c


def hilo_group_products(n, r, groups):
    """Use precomputed prime-label group products from a plotted chart."""
    for product in groups:
        d = gcd(n, product)
        if 1 < d < n:
            return from_divisor(n, r, d)
    return UNRESOLVED


def hilo_progression(n, r, low, high, residue, modulus, cap=None):
    """Complete bounded residue-class scan, conditional on p in this class and band."""
    if modulus <= 0 or low > high:
        raise ValueError("Invalid progression")
    start = low + (residue-low) % modulus
    for j, x in enumerate(range(start, high + 1, modulus)):
        if cap is not None and j >= cap:
            return UNRESOLVED
        if 1 < x < n and n % x == 0:
            return from_divisor(n, r, x)
    return UNRESOLVED


def hilo_exclusions(n, r, low, high, empty_intervals):
    """Only consume previously certified closed exclusions of possible p values."""
    answer = _easy(n, r)
    if answer:
        return answer
    intervals = sorted(empty_intervals)
    def covered(first, last):
        pos = first
        for a, b in intervals:
            if a > b:
                raise ValueError("Invalid exclusion")
            if a > pos:
                break
            pos = max(pos, b+1)
            if pos > last:
                return True
        return pos > last
    left_empty = covered(low, min(r-1, high))
    right_empty = covered(max(r+1, low), high)
    if left_empty and right_empty:
        raise ValueError("Evidence contradicts the stated bracket")
    if left_empty:
        return HIGHER
    if right_empty:
        return LOWER
    return UNRESOLVED


def ellipse_residue(n):
    """Auxiliary tagged-factor bit for odd semiprimes n=11 (mod 24)."""
    if n % 24 != 11:
        raise ValueError("Expected n congruent to 11 modulo 24")
    for b in range(isqrt(n//3) + 1):
        rest = n-3*b*b
        if rest % 2 == 0 and isqrt(rest//2)**2 == rest//2:
            return 1
    return 0


def modular_gap_signature(n, gap, trace=3):
    """Necessary archive gap filter in the norm-one quadratic ring."""
    if n % 2 == 0 or int(jacobi_symbol(trace*trace-4, n)) != -1:
        raise ValueError("Require an odd semiprime and opposite local splitting signs")
    # Coordinates of a+b*z for z*z=trace*z-1. The inverse of z is trace-z.
    def power_of_z(k):
        acc, base = (1, 0), (0, 1) if k >= 0 else (trace, -1)
        def mul(u, v):
            a, b = u
            c, e = v
            return ((a*c-b*e) % n, (a*e+b*c+trace*b*e) % n)
        k = abs(k)
        while k:
            if k & 1:
                acc = mul(acc, base)
            base = mul(base, base)
            k //= 2
        return acc
    return any(power_of_z(n-1+sign*gap) == (1,0) for sign in (-1,1))


def guess_scaled_ratio(n, r, estimated_ratio):
    """Use a model's estimate of p/q, including a learned or rational band center."""
    return "GUESS_HIGHER" if n*estimated_ratio >= r*r else "GUESS_LOWER"


def carry_parity_probability(exponent_sum, bit):
    """Archived uniform 2-adic exponent-split model; this is a probability feature."""
    modulus = 1 << (bit + 1)
    d = (exponent_sum + 1) % modulus
    return Fraction(2*min(d, modulus-d), modulus)




def inverse_box_product(n, side):
    """Reciprocal pairs cancel; unpaired contributions are roots of unity."""
    if not 1 <= side <= (n-1)//2:
        raise ValueError("Box must stay in the lower half")
    v = 1
    for x in range(1, side+1):
        if gcd(x, n) == 1 and pow(x, -1, n) <= side:
            v = v*x % n
    return v


def hilo_quadratic_product(n, r, d):
    """Jacobi(d,n)=-1; on p<2q the full interval catches a root of one prime."""
    if int(jacobi_symbol(d, n)) != -1:
        raise ValueError("Need Jacobi symbol -1")
    g = range_gcd(n, (a*a-d for a in range(1, isqrt(n//2)+1)))
    return from_divisor(n, r, g) if 1 < g < n else UNRESOLVED


def record_vertex_shift(n, r, rank, b, shifted_rank_value):
    """An exact evaluation of F(rank,1/b) discloses the smaller-factor slope."""
    q = b*(shifted_rank_value(rank, Fraction(1,b)) - n)
    if q != int(q):
        raise ValueError("Shifted order statistic did not give an integral slope")
    return from_divisor(n, r, int(q))


def hilo_training_tooth(n, r, tooth):
    """For ordinal labels t, the row prime is the (t+1)-th prime."""
    return compare_values(int(prime(tooth+1)), r)


class HybridComparator:
    """Small stateful reconstruction of the archive's combined-certificate strategy.

    Keeps verified witnesses and exhausted diagonal levels for this n. The
    original implementations add larger block products, Hiary windows,
    multiplier schedules, wheel sieves, and optionally a general factorizer.
    """
    def __init__(self, n, trial_bound=13):
        if trial_bound < 2:
            raise ValueError("Expected trial_bound >= 2")
        self.n = n
        self.trial_bound = trial_bound
        self.trial_done = False
        self.small = None
        self.next_center = isqrt(n) + 1

    def compare(self, r, *, cofactor_budget=96, center_budget=16, exact=False):
        n = self.n
        if self.small is not None:
            return from_divisor(n, r, self.small)
        answer = _easy(n, r)
        if answer:
            return answer
        if not self.trial_done:
            primes = list(primerange(2, min(self.trial_bound, isqrt(n)) + 1))
            g = range_gcd(n, primes)
            if g != 1:
                self.small = g
                return from_divisor(n, r, g)
            self.trial_done = True
        c = n // r
        if c <= self.trial_bound:
            return LOWER
        if c - self.trial_bound <= cofactor_budget:
            g = range_gcd(n, range(self.trial_bound+1, c+1))
            if g == 1:
                return LOWER
            self.small = g
            return from_divisor(n, r, g)
        _, end = _lower_centers(n, r)
        stop = min(end + 1, self.next_center + max(0, center_budget))
        while self.next_center < stop:
            d = _center_factor(n, self.next_center)
            self.next_center += 1
            if d is not None:
                self.small = d
                return from_divisor(n, r, d)
        if self.next_center > end:
            return HIGHER
        return hilo_cofactor_product(n, r) if exact else UNRESOLVED


def hilo_from_jordan2(n, r, j_low, j_high):
    """A certified interval for J_2(n) suffices when it clears the cutoff."""
    k = r*r*(n*n+1) - r**4 - n*n
    return hilo_signed_interval(n, r, k-r*r*j_high, k-r*r*j_low)


def jordan_period_box(n, periods=1):
    """Archived rational enclosure using complete periods and a tail bound."""
    if periods < 1:
        raise ValueError("At least one period required")
    scale = 1 << (4*n.bit_length()+48)
    all_lo = all_hi = unit_lo = unit_hi = 0
    for a in range(1,n+1):
        z = a+periods*n
        lo = sum(scale//(v*v) for v in range(a,z,n))
        lo += scale//(n*z) + scale//(2*z*z)
        upper_error = (scale*n + 4*z**3 - 1)//(4*z**3)
        hi = lo + periods+2 + upper_error
        all_lo += lo
        all_hi += hi
        if gcd(a,n) == 1:
            unit_lo += lo
            unit_hi += hi
    return Fraction(n*n*unit_lo,all_hi), Fraction(n*n*unit_hi,all_lo)


def hilo_bernoulli(n, r):
    """Full-period Bernoulli evaluation of 12*L(-1,chi_0) = -phi(n)."""
    total = sum(6*a*(n-a)-n*n for a in range(1,n+1) if gcd(n,a)==1)
    phi, rem = divmod(-total,n)
    if rem:
        raise ArithmeticError("Bernoulli period gave a nonintegral totient")
    return hilo_from_totient(n, r, phi)


def hilo_measurements(n, r, value, cutoff, *, increasing=True):
    """Compare two independently certified real intervals on a monotone branch."""
    lo, hi = value
    a, b = cutoff
    if lo > hi or a > b:
        raise ValueError("Reversed measurement interval")
    if not increasing:
        return hilo_signed_interval(n, r, a-hi, b-lo)
    return hilo_signed_interval(n, r, lo-b, hi-a)


def hilo_tagged_band(n, r, low, high):
    """Require low <= tagged prime <= high; its identity as p or q is unknown."""
    answer = _easy(n, r)
    if answer:
        return answer
    if low > high:
        raise ValueError("Reversed tagged-prime interval")
    if low*r > n and high < r:
        return LOWER
    if high*r <= n or low >= r:
        return HIGHER
    return UNRESOLVED


def hilo_polynomial_family(n, r, a, b, c):
    """Verify an integral member of a supplied split quadratic F(t)=a*t^2+b*t+c."""
    if a == 0:
        raise ValueError("A quadratic family is required")
    delta1, delta2 = b*b-4*a*c, b*b+4*a*(n-c)
    if min(delta1,delta2)<0:
        return UNRESOLVED
    s, troot = isqrt(delta1), isqrt(delta2)
    if s*s!=delta1 or troot*troot!=delta2:
        return UNRESOLVED
    for z in (-b+troot,-b-troot):
        t, rem = divmod(z,2*a)
        if rem or a*t*t+b*t+c!=n:
            continue
        for v in (2*a*t+b+s,2*a*t+b-s):
            g = gcd(n,v)
            if 1<g<n:
                return from_divisor(n,r,g)
    return UNRESOLVED


def hilo_residue_line(n, r, a, k, xlim, ylim):
    """Thin rectangle reference. Enumerates its modular points to obtain the line."""
    if k < 2 or gcd(a*n,k)!=1:
        raise ValueError("The supplied residue and n must be units mod k")
    b = n*pow(a,-1,k) % k
    x0,x1 = xlim
    y0,y1 = ylim
    if x0>x1 or y0>y1 or (x1-x0)*(y1-y0)>=k:
        return UNRESOLVED
    offset = (n-a*b)//k
    first = last = None
    for x in range(x0,x1+1):
        yres = (offset-b*x)*pow(a,-1,k) % k
        low = y0 + (yres-y0)%k
        if low <= y1:
            if first is None:
                first = (x,low)
            last = (x,y1-(y1-yres)%k)
    if first is None:
        return UNRESOLVED
    x,y = first
    dx,dy = last[0]-x,last[1]-y
    if dx==dy==0:
        p,q = a+k*x,b+k*y
        if p*q==n and 1<q<p:
            return from_divisor(n,r,p)
        return UNRESOLVED
    step = gcd(dx,dy)
    z = Symbol("z")
    poly = Poly((a+k*(x+(dx//step)*z))*(b+k*(y+(dy//step)*z))-n,z)
    if poly.is_zero:
        return UNRESOLVED
    for u in poly.ground_roots():
        if u.is_Integer:
            px,qy = x+(dx//step)*int(u), y+(dy//step)*int(u)
            p,q = a+k*px,b+k*qy
            if x0<=px<=x1 and y0<=qy<=y1 and 1<q<p and p*q==n:
                return from_divisor(n,r,p)
    return UNRESOLVED


def demo():
    pair, path = sawtooth_trace(143)
    print("N=143:", path, "factors", pair, "local index", row_index(*pair))
    for n in (123313, 126187):
        r = 479
        print("N =", n, "row =", r, "column and error =", nearest_column_error(n,r),
              "certified direction =", hilo_slow(n,r))
    for r in (227, 229, 233):
        print("N=9847,", r, hilo_slow(9847, r), hilo_cofactor_product(9847, r),
              hilo_sum_scan(9847, r), hilo_lattice_count(9847, r))


def verify_small_comparisons():
    """Check every integer cutoff in the archived small-pivot audit domain."""
    from functools import partial
    from itertools import combinations

    methods = (hilo_slow, hilo_floor_jumps, hilo_cofactor_product,
               hilo_row_product, hilo_sum_scan, hilo_gap_scan, hilo_modular_sum,
               hilo_prefix_count, hilo_grid, partial(hilo_grid, two_ended=True))
    products = pivots = 0
    for q, p in combinations(primerange(2, 48), 2):
        n = p*q
        upper = n//(2 if q == 2 else 3)
        products += 1
        for r in range(1, upper + 3):
            expected = compare_values(p, r)
            for method in methods:
                actual = method(n, r)
                if actual != expected:
                    raise AssertionError((method, n, r, actual, expected))
            pivots += 1
    return products, pivots, len(methods)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true",
                        help="repeat the ten-method exhaustive small-input audit")
    args = parser.parse_args()
    if args.verify:
        products, pivots, methods = verify_small_comparisons()
        print(f"{products} products, {pivots} pivots per method, {methods} methods passed")
    else:
        demo()
