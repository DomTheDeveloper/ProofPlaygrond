"""Two distinct reading sources. Only the synthetic source receives the answer key."""
from math import gcd
import mpmath as mp
from geometry import fixed_log2, unit_phase


def rounded(value):
    return [int(round(64 * value.real)), int(round(64 * value.imag))]


class SyntheticReadings:
    def __init__(self, p, q, precision):
        self.prec = precision
        self.logs = [fixed_log2(prime, precision) for prime in (p, q)]

    def read(self, f):
        a, b = (unit_phase(v, f, self.prec, -2) for v in self.logs)
        return rounded((1-a) * (1-b))


class PeriodReadings:
    def __init__(self, n):
        self.n = n
        self.nonunits = [a for a in range(1, n+1) if gcd(a, n) != 1]

    def read(self, f):
        with mp.workdps(30):
            s = (2 * mp.pi * mp.j * f.numerator) / (mp.log(2) * f.denominator)
            excluded = mp.fsum(mp.zeta(s, mp.mpf(a)/self.n) for a in self.nonunits)
            quotient = 1 - self.n**(-s) * excluded / mp.zeta(s)
            return rounded(quotient)
