"""Binary polynomials, multiplication carries, and exact equal-width decoding.

A polynomial is packed as an integer whose bit j is the coefficient of X**j.
Products of packed polynomials and products of integers use different operations.
"""
from collections import Counter


def carryless(a, b):
    """Multiply over F2, without reducing by a polynomial modulus."""
    if a.bit_count() < b.bit_count():
        a, b = b, a
    product = 0
    while b:
        bit = b & -b
        product ^= a << (bit.bit_length() - 1)
        b ^= bit
    return product


def outgoing_carries(p, q):
    """Compute schoolbook outgoing carries c_1,...,c_(2w), with c_0=0."""
    width = max(p.bit_length(), q.bit_length())
    q_reversed = int(f'{q:0{width}b}'[::-1], 2)
    carry = 0
    for j in range(2 * width):
        shift = width - 1 - j
        aligned = q_reversed >> shift if shift >= 0 else q_reversed << -shift
        raw = (p & aligned).bit_count()
        carry = (raw + carry) // 2
        yield carry
    assert carry == 0


def column_mask(p, q):
    """Pack the parity of each incoming carry, with c_0=0."""
    return sum((c & 1) << j for j,c in enumerate(outgoing_carries(p,q), start=1))


def remainder(a, m):
    n = m.bit_length()
    while a.bit_length() >= n:
        a ^= m << (a.bit_length() - n)
    return a


def exact_quotient(a, b):
    n = b.bit_length()
    q = 0
    while a.bit_length() >= n:
        shift = a.bit_length() - n
        q |= 1 << shift
        a ^= b << shift
    assert a == 0
    return q


def gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a


def squarefree_parts(f):
    """Use the fixed subspace of z -> z**2 modulo the squarefree polynomial f."""
    if f == 1:
        return []
    n = f.bit_length() - 1
    mask = (1 << n) - 1
    pivots = [0] * n
    kernel = []
    column = 1
    for j in range(n):
        e = 1 << j
        v = ((column ^ e) << n) | e
        while v.bit_length() > n:
            i = v.bit_length() - n - 1
            if not pivots[i]:
                pivots[i] = v
                break
            v ^= pivots[i]
        else:
            kernel.append(v & mask)
        column <<= 1
        if column >> n:
            column ^= f
        column <<= 1
        if column >> n:
            column ^= f
    pieces = [f]
    for idempotent in kernel:
        if len(pieces) == len(kernel):
            break
        split = []
        for part in pieces:
            divisor = gcd(part, idempotent)
            if 1 < divisor < part:
                split.extend((divisor, exact_quotient(part, divisor)))
            else:
                split.append(part)
        pieces = split
    assert len(pieces) == len(kernel)
    return pieces


def factor_polynomial(f):
    """Deterministic Berlekamp factoring, including repeated irreducibles."""
    if f < 1:
        raise ValueError('expected a nonzero polynomial')
    multiplicities = Counter()
    scale = 1
    while f != 1:
        degree = f.bit_length() - 1
        odds = 2 * ((4 ** ((degree + 1) // 2) - 1) // 3)
        derivative = (f & odds) >> 1
        repeated = gcd(f, derivative)
        for part in squarefree_parts(exact_quotient(f, repeated)):
            multiplicities[part] += scale
        f = sum(((repeated >> (2 * i)) & 1) << i
                for i in range((repeated.bit_length() + 1) // 2))
        scale *= 2
    return sorted(multiplicities.items(), key=lambda x: (-x[0].bit_length(), x[0]))


class BalancedDivisors:
    """Count degree-d divisors, then enumerate exactly those choices."""

    def __init__(self, f, d):
        self.degree = d
        self.factors = factor_polynomial(f)
        self.suffix = [[0] * (d + 1) for _ in range(len(self.factors) + 1)]
        self.suffix[-1][0] = 1
        for i in reversed(range(len(self.factors))):
            poly, multiplicity = self.factors[i]
            step = poly.bit_length() - 1
            here, tail = self.suffix[i:i + 2]
            # Truncated product with 1 + z**step + ... + z**(m*step).
            for k in range(d + 1):
                here[k] = tail[k]
                if k >= step:
                    here[k] += here[k - step]
                cutoff = k - (multiplicity + 1) * step
                if cutoff >= 0:
                    here[k] -= tail[cutoff]

    @property
    def count(self):
        return self.suffix[0][self.degree]

    def values(self,degree=None):
        target = self.degree if degree is None else degree
        if not 0 <= target <= self.degree:
            raise ValueError('degree exceeds the precomputed table')
        stack = [(0,target,1)]
        while stack:
            i,left,product = stack.pop()
            if not self.suffix[i][left]:
                continue
            if left == 0:
                yield product
                continue
            poly,multiplicity = self.factors[i]
            step = poly.bit_length()-1
            limit = min(multiplicity,left//step)
            children = []
            for exponent in range(limit+1):
                remaining = left-exponent*step
                if self.suffix[i+1][remaining]:
                    children.append((i+1,remaining,product))
                if exponent < limit:
                    product = carryless(product,poly)
            stack.extend(reversed(children))


def decode(n, width, masks):
    """Try a public or supplied list of carry-parity words. Verify integer factors."""
    d = width - 1
    choices = []
    for mask in dict.fromkeys(masks):
        f = n ^ mask
        if f < 1 or f.bit_length() != 2 * d + 1 or f % 2 == 0:
            continue
        choices.append((BalancedDivisors(f, d), mask))
    choices.sort(key=lambda pair: pair[0].count)
    counts = {mask: entry.count for entry, mask in choices}
    tested = 0
    for entry, mask in choices:
        for r in entry.values():
            tested += 1
            if 1 < r < n and n % r == 0:
                s = n // r
                if s.bit_length() == width:
                    return (min(r, s), max(r, s)), counts, tested
    return None, counts, tested


def correct_edges(n, width, mask):
    """Force known constant, degree, first two carry bits, and leading output bits."""
    degree = 2 * (width - 1)
    if degree < 2:
        raise ValueError('width must be at least two')
    within = (1 << degree) - 1
    return (mask & within & ~3) | ((n ^ (1 << degree)) & ~within)


def exact_mean(degree):
    from fractions import Fraction
    if degree == 0:
        return Fraction(1)
    fourth = 4 ** (degree - 1)
    return Fraction((3 * degree + 23) * fourth - 8, 18 * fourth)
