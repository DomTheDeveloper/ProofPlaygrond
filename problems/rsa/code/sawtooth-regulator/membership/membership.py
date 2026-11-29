"""Verify a row decision from a compact midpoint witness for a real quadratic order."""
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "vendor"))
from midpoint import Infrastructure, State


def legendre(value, prime):
    symbol = pow(value % prime, (prime - 1) // 2, prime)
    return -1 if symbol == prime - 1 else symbol


def eligible(n, t):
    """Assumes t is prime. The small-prime list in this study is independently sieved."""
    return n % 4 == 3 and t % 8 == 5 and gcd(n, t) == 1 and legendre(n, t) == 1


@dataclass(frozen=True)
class RootState(State):
    witness: int | None
    sign: int


class TrackedInfrastructure(Infrastructure):
    """Carry the congruence witness**2 = sign * Q (mod N) through ideal jumps."""

    def __init__(self, n, t, precision):
        super().__init__(n * t, precision)
        self.n = n
        self.proper_divisors = set()

    def remember(self, state, witness, sign):
        if witness is not None and (witness * witness - sign * state.q) % self.n:
            raise ArithmeticError("modular norm invariant failed")
        return RootState(state.p, state.q, state.lo, state.hi, witness, sign)

    def step_root(self, witness, sign, z, old_q):
        divisor = gcd(old_q, self.n)
        if 1 < divisor < self.n:
            self.proper_divisors.add(divisor)
        if witness is None or divisor != 1:
            return None, sign
        value = witness * z * pow(old_q, -1, self.n) % self.n
        return value, sign

    def first(self):
        return self.remember(super().first(), 1, 1)

    def forward(self, state):
        following = super().forward(state)
        value, sign = self.step_root(state.witness, -state.sign, following.p, state.q)
        return self.remember(following, value, sign)

    def backward(self, state):
        previous = super().backward(state)
        value, sign = self.step_root(state.witness, -state.sign, state.p, state.q)
        return self.remember(previous, value, sign)

    def square(self, state):
        reduced = super().square(state)
        p, q = state.p, state.q
        content = gcd(q, 2 * p)
        side = q // content
        coefficient = pow(2 * p // content, -1, side) if side > 1 else 0
        p += coefficient * ((self.d - p * p) // content)
        q = side * side
        # The unreduced square has a known square norm, even if a previous
        # denominator was noninvertible.
        value, sign = side % self.n, 1
        while q > self.root:
            z = -p % q
            if 2 * z > q:
                z -= q
            change = z * z - self.d
            value, sign = self.step_root(value, sign if change > 0 else -sign, z, q)
            p, q = z, abs(change) // q
        p = self.root - (self.root - p) % q
        if (p, q) != (reduced.p, reduced.q):
            raise ArithmeticError("two implementations of ideal reduction disagreed")
        return self.remember(reduced, value, sign)


def from_interval(n, t, lower, upper):
    """Use only N, t and a certified width-at-most-one interval for a positive mR.

    t=1 also serves as an untwisted control. The positive result is independently
    checkable by integer divisibility or by squaring the modular witness.
    """
    lower, upper = Fraction(lower), Fraction(upper)
    if n <= 1 or t < 1 or n * t % 4 != 3 or gcd(n, t) != 1:
        raise ValueError("unsupported product or multiplier")
    if lower <= 0 or upper < lower or upper - lower > 1:
        raise ValueError("a positive enclosure of width at most one is required")
    target_value = (lower + upper) / 2
    ceiling = -(-target_value.numerator // target_value.denominator)
    shifts = max(1, ceiling.bit_length())
    bits = shifts + 2 * (n * t).bit_length().bit_length() + 64
    infra = TrackedInfrastructure(n, t, bits)
    state = infra.first()
    scaled = target_value.numerator * infra.scale // target_value.denominator
    for j in range(shifts, 0, -1):
        if j < shifts:
            state = infra.square(state)
        target = scaled >> j
        state = infra.bracket(state, target)
        if state.hi - state.lo > infra.scale // 16:
            raise ArithmeticError("navigation lost its distance precision")
        for visit in infra.neighborhood(state, target):
            q = visit.q
            if q <= 1 or (2 * visit.p) % q:
                continue
            result = dict(center_P=visit.p, center_Q=q, halving=j,
                          squarings=infra.squarings, reductions=infra.reductions,
                          neighbors=infra.neighbor_calls)
            factor = gcd(n, q)
            if 1 < factor < n:
                return dict(result, outcome="factor", divisor=factor)
            if t == 1 and q == 2:
                return dict(result, outcome="untwisted_center_2")
            if t != 1 and eligible(n, t) and q == t and visit.witness is not None and visit.sign == 1:
                assert (visit.witness**2 - t) % n == 0
                return dict(result, outcome="square_root", root=visit.witness)
            return dict(result, outcome="unproductive_center")
    if infra.proper_divisors:
        return dict(outcome="factor_during_navigation", divisor=min(infra.proper_divisors))
    return dict(outcome="inconclusive")


def direct_center(n, t):
    """Independent ordinary CF evaluation, with convergents reduced modulo N."""
    d = n * t
    floor = isqrt(d)
    p, q, a = 0, 1, floor
    prev, current = 0, 1
    step = 0
    while True:
        step += 1
        prev, current = current, (a * current + prev) % n
        p = a * q - p
        q = (d - p * p) // q
        a = (floor + p) // q
        sign = -1 if step % 2 else 1
        if (current * current - sign * q) % n:
            raise ArithmeticError("continued-fraction norm identity failed")
        if q > 1 and 2 * p % q == 0:
            return dict(P=p, Q=q, sign=sign, root=current, steps=step)
        if q == 1:
            raise ArithmeticError("missing nontrivial center in the even period")


def first_residue_in_interval(left, right, modulus, residues):
    """Return a possible integer representative, covering [left,right] inclusively."""
    for residue in residues:
        candidate = left + (residue - left) % modulus
        if candidate <= right:
            return candidate
    return None


def classify_child(n, left, right, certificate, t):
    """Return exact membership, exact exclusion, or unknown for the larger prime."""
    if certificate["outcome"] in ("factor", "factor_during_navigation"):
        divisor = certificate["divisor"]
        if not 1 < divisor < n or n % divisor:
            raise ValueError("incorrect divisor certificate")
        return "in" if left <= max(divisor, n // divisor) <= right else "out"
    if certificate["outcome"] != "square_root":
        return "unknown"
    if not eligible(n, t) or (certificate["root"]**2 - t) % n:
        raise ValueError("incorrect square-root certificate")
    residues = sorted({(x * x) % t for x in range(1, t)})
    # Restrict to odd row labels, represented modulo 2t.
    residues = [r if r % 2 else r + t for r in residues]
    return ("out" if first_residue_in_interval(left, right, 2 * t, residues) is None
            else "unknown")
