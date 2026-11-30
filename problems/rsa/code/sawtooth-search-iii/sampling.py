"""Exact sampling variances for the signed Hurwitz moment, in squared sum units."""

from fractions import Fraction
from math import isqrt
from class_moments import six_hurwitz


def variance_and_energy(n: int) -> tuple[int, Fraction, Fraction, Fraction]:
    """Return V, uniform and optimal variances, and the second weighted moment.

    Each draw selects a nonnegative trace index. Positive indices combine
    the two equal terms from t and -t. No unknown factor enters the weights.
    """
    if n < 2 or isqrt(n)**2 == n:
        raise ValueError("expected a nonsquare greater than one")
    weights = []
    energy = 0
    for t in range(isqrt(4*n) + 1):
        sixths = (n-t*t)*six_hurwitz(4*n-t*t)
        weight = sixths if t == 0 else 2*sixths
        weights.append(weight)
        energy += (n-t*t)*weight
    total = sum(weights)
    if total % 6:
        raise ArithmeticError("expected an integral moment")
    uniform = Fraction(len(weights)*sum(w*w for w in weights) - total**2, 36)
    optimal = Fraction(sum(abs(w) for w in weights)**2 - total**2, 36)
    return total // 6, uniform, optimal, Fraction(energy, 6)


if __name__ == "__main__":
    import sys

    for n in map(int, sys.argv[1:] or [143, 899, 1517, 3599]):
        total, uniform, optimal, energy = variance_and_energy(n)
        # RMS <= n requires at least this many independent optimal draws.
        draws = -(-optimal // (n*n))
        print(f"N={n}, V={total}, energy={energy}, uniform variance={uniform}, "
              f"optimal variance={optimal}, draws for RMS <= N: {draws}")
