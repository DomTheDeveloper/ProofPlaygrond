"""Public arithmetic for recovering a balanced row from rounded spectral samples."""
import cmath
import math
from dataclasses import dataclass
from fractions import Fraction
import mpmath as mp


def fixed_log2(value, bits):
    with mp.workprec(bits + 80):
        return int(mp.nint(mp.log(value, 2) * (1 << bits)))


def unit_phase(log_fixed, f, precision, multiplier=1):
    denominator = f.denominator << precision
    remainder = (multiplier * log_fixed * f.numerator) % (2 * denominator)
    return cmath.rect(1.0, math.pi * (remainder / denominator))


@dataclass(frozen=True)
class Bracket:
    step: int = 0
    h: int = 0

    def band(self):
        denominator = 16 << self.step
        return Fraction(self.h, denominator), Fraction(self.h + 16, denominator)

    def query(self):
        scale = 16 << self.step
        if self.h < 16:
            denom = self.h + 16
            return Fraction(scale, denom), 1, self.h / denom, 16 / denom
        half_turn = self.h // 16
        return (Fraction(half_turn * scale, self.h), (-1 if half_turn % 2 else 1),
                0.0, 16 * half_turn / self.h)

    def advance(self, oriented, start, span):
        # Any true oriented score lies in this band. Acos is decreasing on [-1,1].
        error = 1 / 125
        upper = min(1.0, oriented + error)
        lower = max(-1.0, oriented - error)
        if upper < lower:
            raise ValueError('Reading is incompatible with a cosine')
        left = max(0.0, (math.acos(upper)/math.pi - start)/span - 1e-10)
        right = min(1.0, (math.acos(lower)/math.pi - start)/span + 1e-10)
        offset = min(112, math.floor(128 * left))
        if left > right or not (0 <= offset/128 <= left <= right <= (offset+16)/128):
            raise ValueError('Reading is incompatible with this interval')
        return Bracket(self.step + 3, 8 * self.h + offset)


class Decoder:
    def __init__(self, n):
        self.n = n
        self.bits = (n.bit_length()+1)//2
        self.prec = self.bits + 100
        self.log_n = fixed_log2(n, self.prec)
        self.state = Bracket()

    def consume(self, reading):
        f, sign, start, span = self.state.query()
        phase = unit_phase(self.log_n, f, self.prec)
        quotient = complex(*reading)/64
        normalized = phase.real - (phase * quotient).real/2
        self.state = self.state.advance(sign * normalized, start, span)

    def center_row(self):
        with mp.workprec(self.prec + 64):
            center = mp.ldexp(mp.mpf(self.state.h+8), -(self.state.step+4))
            return int(mp.nint(mp.sqrt(self.n)*mp.power(2, center/2)))

    def finish(self):
        center = self.center_row()
        for p in range(center-2, center+3):
            if p > 1 and p % 2 and p*p > self.n and self.n % p == 0:
                return p, self.n // p
        raise ArithmeticError('No divisor near the final midpoint')
