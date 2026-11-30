"""Exact quadratic-filter counts and linear-recurrence orders without full CRT lists."""

from math import gcd, prod

from prefix_rank import _allowed, _odd_prime


def local_sets(n, primes):
    primes = tuple(sorted(set(primes)))
    if any(not _odd_prime(p) or n % p == 0 for p in primes):
        raise ValueError("use distinct odd prime moduli coprime to n")
    return [(p, _allowed(p, n % p)) for p in primes]


def parity_factors(n, primes):
    """A factored wheel polynomial over F_2 modulo X^M-1.

    Each pair (e, a) represents A(X^e), where bit i of a is coefficient i
    of the local polynomial A. The returned product remains unevaluated.
    """
    local = local_sets(n, primes)
    modulus = prod(p for p, _ in local)
    factors = []
    for p, residues in local:
        other = modulus // p
        exponent = other * pow(other, -1, p)
        factors.append((exponent, sum(1 << r for r in residues)))
    return modulus, factors


def poly_gcd_binary(a, b):
    """Euclidean algorithm for F_2[x], with coefficients packed as bits."""
    while b:
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


def recurrence_orders(n, primes, width):
    """Minimal constant-coefficient orders for the sliding count and its parity."""
    if width <= 0:
        raise ValueError("expected a positive window width")
    support = sub_support = dc = primitive = modulus = 1
    for p, residues in local_sets(n, primes):
        poly = sum(1 << a for a in residues)
        divisor = poly_gcd_binary(poly, (1 << p) | 1)
        local = p - (divisor.bit_length() - 1)
        at_one = len(residues) % 2
        modulus *= p
        support *= local
        sub_support *= local if width % p == 0 else at_one
        dc *= at_one
        primitive *= local - at_one
    return dict(period=modulus, rational=modulus-gcd(modulus, width)+1,
                binary=support-sub_support+(width % 2)*dc,
                primitive_binary_modes=primitive)


class LocalMaskRank:
    """Precompute a bounded wheel and one periodic bit mask per remaining prime.

    Input and output concern only the specified finite set of tests. The optional
    width hint sizes the index and has no effect on correctness.
    """

    def __init__(self, n, primes, *, width_hint, block_bits=65_536, wheel_cap=None):
        if width_hint < 0 or block_bits < 1 or (wheel_cap is not None and wheel_cap < 1):
            raise ValueError("invalid index dimensions")
        local = local_sets(n, primes)
        self.modulus = prod(p for p, _ in local)
        self.mass = prod(len(a) for _, a in local)
        self.at_zero = int(all(0 in a for _, a in local))
        self.half = (self.modulus + 1) // 2
        self.half_mass = (self.mass + self.at_zero) // 2
        self.block = min(block_bits, max(1, width_hint))
        if wheel_cap is None:
            wheel_cap = max(1, abs(n).bit_length())**3
        limit = min(wheel_cap, max(1, width_hint // self.block))
        self.stride = 1
        split = 0
        # Leave at least one local test for the progression counter when possible.
        for p, _ in local[:-1]:
            if self.stride*p > limit:
                break
            self.stride *= p
            split += 1
        wheel = [(p, set(a)) for p, a in local[:split]]
        self.lanes = [r for r in range(self.stride) if all(r % p in a for p, a in wheel)]
        self.ones = (1 << self.block) - 1
        self.tables = []
        for p, residues in local[split:]:
            inv = pow(self.stride, -1, p)
            template = sum(1 << (r*inv % p) for r in residues)
            copies = (self.block + 2*p - 2) // p
            repeated = template * (((1 << (p*copies)) - 1) // ((1 << p) - 1))
            phases = tuple((repeated >> shift) & self.ones for shift in range(p))
            self.tables.append((p, inv, phases))

    def _arc(self, start, stop):
        """Half-open interval with no period decomposition. Uses bounded chunks."""
        total = 0
        for r in self.lanes:
            first = -((r-start)//self.stride)
            end = -((r-stop)//self.stride)
            if first >= end:
                continue
            # u = r + stride*j. A phase shift suffices for each remaining prime.
            tables = [(p, (r*inv) % p, phases) for p, inv, phases in self.tables]
            for j in range(first, end, self.block):
                bits = self.ones
                for p, shift, phases in tables:
                    bits &= phases[(j+shift) % p]
                length = min(self.block, end-j)
                if length < self.block:
                    bits &= (1 << length)-1
                total += bits.bit_count()
        return total

    def _nearest_anchor(self, endpoint):
        periods, r = divmod(endpoint, self.modulus)
        offset = min((0, self.half, self.modulus), key=lambda a: abs(a-r))
        if offset == 0:
            within = 0
        elif offset == self.modulus:
            within = self.mass
        else:
            within = self.half_mass
        return periods*self.modulus + offset, periods*self.mass + within

    def _from_anchor(self, endpoint, anchor, value):
        if endpoint < anchor:
            return value - self._arc(endpoint, anchor)
        if endpoint > anchor:
            return value + self._arc(anchor, endpoint)
        return value

    def count(self, low, high):
        """Exact count on the inclusive interval, including arbitrary signed endpoints."""
        if high < low:
            return 0
        periods, length = divmod(high-low+1, self.modulus)
        complete = periods*self.mass
        if not length:
            return complete
        start = low % self.modulus
        stop = start + length
        a, va = self._nearest_anchor(start)
        b, vb = self._nearest_anchor(stop)
        anchor_cost = abs(a-start) + abs(b-stop)
        complement = self.modulus - length
        if anchor_cost < min(length, complement):
            return complete + self._from_anchor(stop, b, vb) - self._from_anchor(start, a, va)
        if length <= complement:
            return complete + self._arc(start, stop)
        return complete + self.mass - self._arc(stop, start+self.modulus)


class ReflectionParity:
    """Parity using only integer arithmetic, assuming the supplied moduli are primes."""

    def __init__(self, n, primes):
        primes = tuple(sorted(set(primes)))
        if any(p < 3 or p % 2 == 0 or n % p == 0 for p in primes):
            raise ValueError("requires odd prime inputs coprime to n")
        self.tests = [(p, n % p) for p in primes]
        self.modulus = prod(primes)
        self.at_zero = self._passes(0)

    def _passes(self, u):
        for p, residue in self.tests:
            value = ((u % p)**2 - residue) % p
            if pow(value, (p-1)//2, p) == p-1:
                return 0
        return 1

    def parity(self, low, high):
        if high < low:
            return 0
        m = self.modulus
        full, rem = divmod(high-low+1, m)
        h, delta = divmod(low+high, m)
        if 2*delta > m:
            h += 1
            delta -= m
        # Each plan consists of a known parity and a correction on [start, stop).
        start, stop = sorted((high+1, high+1-delta))
        plans = (((h+1)*self.at_zero, start, stop),
                 (full*self.at_zero, low, low+rem),
                 ((full+1)*self.at_zero, low+rem, low+m))
        base, start, stop = min(plans, key=lambda plan: plan[2]-plan[1])
        return (base + sum(self._passes(u) for u in range(start, stop))) % 2
