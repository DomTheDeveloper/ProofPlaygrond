"""Jump to a continued-fraction midpoint from a positive regulator multiple.

The order is Z[sqrt(D)]. Its ideals are represented by (Q, P+sqrt(D)).
Every change to an ideal uses integer arithmetic. Logarithmic distances
have outward-rounded integer endpoints over a common power of two.
"""
from dataclasses import dataclass
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt


@dataclass(frozen=True)
class State:
    p: int
    q: int
    lo: int
    hi: int


@dataclass(frozen=True)
class Split:
    factors: tuple
    center: tuple
    halving: int
    squarings: int
    reductions: int
    neighbor_calls: int


class Infrastructure:
    def __init__(self, d, scale_bits):
        if d < 2 or isqrt(d)**2 == d:
            raise ValueError('D must be a positive nonsquare above one')
        self.d = d
        self.root = isqrt(d)
        self.scale = 1 << scale_bits
        digits = (scale_bits+2*d.bit_length().bit_length()+32)*30103//100000+20
        self.nearest = Context(prec=digits, rounding=ROUND_HALF_EVEN)
        self.down = Context(prec=digits, rounding=ROUND_FLOOR)
        self.up = Context(prec=digits, rounding=ROUND_CEILING)
        root = self.nearest.sqrt(Decimal(d))
        self.root_lo = self.nearest.next_minus(root)
        self.root_hi = self.nearest.next_plus(root)
        self.scaled_one = Decimal(self.scale)
        self.cached_length = lru_cache(maxsize=2048)(lambda z: self._length_magnitude(z,1))
        self.squarings = self.reductions = self.neighbor_calls = 0

    def _length_magnitude(self, z, y):
        if not z or not y:
            return 0,0
        # 1/2 log |(z+y*sqrt(D))/(z-y*sqrt(D))|. The squared difference
        # is an exact nonzero integer, even when z is extremely close to sqrt(D).
        down, up, nr = self.down, self.up, self.nearest
        log_norm = nr.ln(Decimal(abs(self.d*y*y-z*z)))
        low = nr.next_minus(nr.ln(down.add(Decimal(z),down.multiply(y,self.root_lo))))
        high = nr.next_plus(nr.ln(up.add(Decimal(z),up.multiply(y,self.root_hi))))
        low = down.subtract(low,up.divide(nr.next_plus(log_norm),2))
        high = up.subtract(high,down.divide(nr.next_minus(log_norm),2))
        left = down.multiply(low,self.scaled_one).to_integral_value(rounding=ROUND_FLOOR)
        right = up.multiply(high,self.scaled_one).to_integral_value(rounding=ROUND_CEILING)
        return int(left),int(right)

    def shifted(self, lo, hi, z):
        a,b = self.cached_length(abs(z))
        return (lo+a,hi+b) if z >= 0 else (lo-b,hi-a)

    def first(self):
        return State(self.root,1,0,0)

    def forward(self, state):
        self.neighbor_calls += 1
        p = ((self.root+state.p)//state.q)*state.q-state.p
        q = (self.d-p*p)//state.q
        lo, hi = self.shifted(state.lo,state.hi,p)
        return State(p,q,lo,hi)

    def backward(self, state):
        self.neighbor_calls += 1
        q = (self.d-state.p*state.p)//state.q
        p = ((self.root+state.p)//q)*q-state.p
        lo,hi = self.shifted(state.lo,state.hi,-state.p)
        return State(p,q,lo,hi)

    def square(self, state):
        """Square the ideal, remove its integer content, then reduce."""
        self.squarings += 1
        p,q = state.p,state.q
        g = gcd(q,2*p)
        reduced_q = q//g
        coefficient = pow(2*p//g,-1,reduced_q) if reduced_q > 1 else 0
        p += coefficient*((self.d-p*p)//g)
        q = reduced_q**2
        lo,hi = 2*state.lo,2*state.hi
        u,v = 1,0
        while q > self.root:
            z = (-p) % q
            if 2*z > q:
                z -= q
            q = abs((self.d-z*z)//q)
            p = z
            # Accumulate all distance corrections algebraically. A rational
            # content acts identically on the embeddings and can be removed.
            u,v = u*z + self.d*v, u+v*z
            content = gcd(u,v)
            u,v = u//content,v//content
            self.reductions += 1
        if u and v:
            a,b = self._length_magnitude(abs(u),abs(v))
            lo,hi = (lo+a,hi+b) if (u>0)==(v>0) else (lo-b,hi-a)
        p = self.root-(self.root-p)%q
        return State(p,q,lo,hi)

    def bracket(self, state, target):
        """Leave the state whose distance midpoint is just left of target."""
        while state.lo + state.hi > 2*target:
            state = self.backward(state)
        while True:
            following = self.forward(state)
            if following.lo + following.hi > 2*target:
                return state
            state = following

    def neighborhood(self, left, target):
        """Include all states whose true distance could be within one of target."""
        state = left
        while state.hi >= target-self.scale:
            yield state
            state = self.backward(state)
        state = self.forward(left)
        while state.lo <= target+self.scale:
            yield state
            state = self.forward(state)


def dyadic_positions(d, value, last):
    """Yield states near value/2^j for decreasing j, retaining one lifted path."""
    value = Fraction(value)
    if value<=0 or last<0:
        raise ValueError('expected a positive distance and a nonnegative final exponent')
    ceiling = (value.numerator+value.denominator-1)//value.denominator
    shifts = max(last,ceiling.bit_length())
    bits = shifts+2*d.bit_length().bit_length()+64
    infra = Infrastructure(d,bits)
    state = infra.first()
    scaled = value.numerator*infra.scale//value.denominator
    for j in range(shifts,last-1,-1):
        if j < shifts:
            state = infra.square(state)
        target = scaled >> j
        state = infra.bracket(state,target)
        if state.hi-state.lo > infra.scale//16:
            raise ArithmeticError('lost precision while navigating the principal cycle')
        yield j,infra,state,target


def locate(d, lower, upper):
    """Bracket a specified positive distance interval, with no regulator required."""
    lower,upper = Fraction(lower),Fraction(upper)
    if not 0 < lower <= upper or upper-lower > 1:
        raise ValueError('expected a positive interval of width at most one')
    for _,infra,left,target in dyadic_positions(d,(lower+upper)/2,0):
        pass
    return bracket_interval(infra,left,target,lower,upper)


def bracket_interval(infra,left,target,lower,upper):
    """Certify both ends of an interval from an existing nearby state."""
    low = lower.numerator*infra.scale//lower.denominator
    high = -((-upper.numerator*infra.scale)//upper.denominator)
    while left.hi > low:
        left = infra.backward(left)
    right = infra.forward(left)
    steps = 1
    while right.lo < high:
        right = infra.forward(right)
        steps += 1
    return infra,left,right,steps,target


def factor_from_multiple(n, lower, upper, *, multiplier=1):
    """Find a proper factor when sqrt(multiplier*n) has a productive even center.

    [lower, upper] must enclose mR for the integer order for some positive m.
    R denotes its ordinary regulator when the negative Pell equation is
    insoluble. More generally a multiple of the positive-Pell-unit logarithm
    is suitable for an even period. No factor labels or class number are used.
    """
    lo, hi = Fraction(lower), Fraction(upper)
    if n <= 1 or multiplier < 1 or gcd(n,multiplier) != 1:
        raise ValueError('n must exceed one and multiplier must be positive and coprime to n')
    if not 0 < lo <= hi or hi-lo > 1:
        raise ValueError('expected a positive distance interval of width at most one')
    number = n*multiplier
    for j,infra,state,target in dyadic_positions(number,(lo+hi)/2,1):
        for visit in infra.neighborhood(state,target):
            if visit.q > 1 and (2*visit.p) % visit.q == 0:
                factor = gcd(visit.q,n)
                if 1 < factor < n:
                    factors = tuple(sorted((factor,n//factor)))
                    return Split(factors,(visit.p,visit.q),j,infra.squarings,
                                 infra.reductions,infra.neighbor_calls)
    return None
