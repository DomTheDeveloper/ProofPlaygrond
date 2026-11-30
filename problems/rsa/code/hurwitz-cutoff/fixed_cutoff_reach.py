"""Integer certificates for a sufficient size at which both half-windows pass."""

import json
from fractions import Fraction
from math import isqrt

from prefix_rank import _allowed
from verify_cutoff import primes_through


# The spectral estimate uses a 128th moment (64-fold cyclic sums).
SUMMANDS = 64
SCALE = 1 << 20


def cyclic_square(coeff):
    """One exact convolution of a coefficient vector on Z/pZ with itself."""
    p = len(coeff)
    return [sum(x * coeff[(j-i) % p] for i, x in enumerate(coeff)) for j in range(p)]


def local_bound(p, n):
    allowed = _allowed(p, n)
    a = len(allowed)
    coeff = [0]*p
    for r in allowed:
        coeff[r] = 1
    total = a
    t = 1
    while t < SUMMANDS:
        coeff = cyclic_square(coeff)
        total *= total
        t *= 2
    assert t == SUMMANDS and sum(coeff) == total
    # The maximal Fourier magnitude occurs at both c and -c.
    moment = p*sum(z*z for z in coeff)-total*total
    assert moment >= 0
    target = moment*SCALE**(2*t)
    lo, hi = 0, SCALE
    while lo < hi:
        m = (lo+hi)//2
        if 2*total*total*m**(2*t) >= target:
            hi = m
        else:
            lo = m+1
    # A bound of one also follows directly from the triangle inequality.
    return lo


def smaller_half_lower_bound(bits):
    # (1 + 3033/50000)^2 < 9/8.
    assert 8*(50000+3033)**2 < 9*50000**2
    return isqrt((3033**2) << (bits-1))//100000


def certificate():
    first = second = Fraction(1)
    envelope = []
    thresholds = []
    for p in primes_through(251)[1:]:
        nonsquare = next(x for x in range(2,p) if pow(x, (p-1)//2, p) == p-1)
        square_v = local_bound(p, 1)
        nonsquare_v = local_bound(p, nonsquare)
        v = Fraction(max(square_v, nonsquare_v), SCALE)
        envelope.append(dict(p=p, nonsquare=nonsquare, square_numerator=square_v,
                             nonsquare_numerator=nonsquare_v))
        first *= 1+p*v
        second *= 1+v
        if p in (53,199,251):
            discrepancy = first-second
            radius = 1 + discrepancy.numerator//discrepancy.denominator
            length = 2*radius-1
            b = 1
            while smaller_half_lower_bound(b) < length:
                b += 1
            assert smaller_half_lower_bound(b-1) < length <= smaller_half_lower_bound(b)
            thresholds.append(dict(cutoff=p, bits_guaranteeing_both_halves_nonempty=b,
                                   sufficient_interval_length=length, tent_radius=radius))
    return dict(summands=SUMMANDS, scale=SCALE, thresholds=thresholds, local_bounds=envelope)


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
