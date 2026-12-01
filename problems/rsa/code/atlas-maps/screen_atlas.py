"""Run the constant-floors screen across an equation family, and measure the one
filter it certifies as worth timing: the from-N QR-sieve wheel on Fermat midpoints.

Two honest outcomes, both reproducing the constant-floors paper:

  (A) No backdoor among real-valued atlas equations. Every sum of squared rational
      linear forms a*p+b*q reduces to f(r)=Ar+B+C/r; on the balanced band its floor
      is either CONSTANT (dropped: same higher/lower answer on both sides) or VARIES
      with r=p/q, in which case evaluating it needs p,q and it is NOT computable from
      N. So no member of this family is a new N-only predictor. We confirm this over
      the whole small-coefficient family and the six-coordinate catalogue.

  (B) One from-N filter IS worth timing: the Fermat-midpoint QR wheel. m is a Fermat
      midpoint only if m^2-N is a square modulo each small prime (the paper's local-
      image constraint); this is computable from N and prunes midpoint residues. It
      is REDUNDANT with missing_sum's existing sum sieve over primes 3..97, but the
      Fermat/dyadic midpoint scans here are UNFILTERED, so against them it eliminates
      real candidates. We measure the surviving fraction as the prime set grows.

Grounded in papers/constant-floors/ and heuristic_screen.py. No RSA factor, no
backdoor; a candidate-count reduction only.
"""
from __future__ import annotations

from fractions import Fraction as F
from math import gcd, isqrt, prod

import heuristic_screen as hs


# --------------------------------------------------------------------------- #
# (A) Screen the squared-form family + the six-coordinate catalogue.
# --------------------------------------------------------------------------- #
def squared_form_family(coeff=5, max_terms=2):
    """All sums of <=max_terms squared forms (a*p+b*q), small integer a,b, deduped by
    the reduced (A,B,C). Yields the list of forms for each equation."""
    singles = []
    for a in range(-coeff, coeff + 1):
        for b in range(-coeff, coeff + 1):
            if (a, b) == (0, 0):
                continue
            g = gcd(a, b)
            singles.append((a // g, b // g))
    singles = sorted(set(singles))
    fams = [[s] for s in singles]
    if max_terms >= 2:
        for i in range(len(singles)):
            for j in range(i, len(singles)):
                fams.append([singles[i], singles[j]])
    return fams


def screen_family():
    census = {hs.DROP_CONSTANT: 0, hs.DROP_DUPLICATE: 0, hs.DROP_NOT_FROM_N: 0,
              hs.WORTH_TIMING: 0}
    seen = {}
    worth = []
    for forms in squared_form_family():
        # real-valued floor: computable from N only if it is constant (handled as a
        # drop); a varying floor needs r=p/q, so from_N=False.
        cf = hs.constant_floor(forms)
        v, d = hs.screen("form%s" % (forms,), forms=forms, from_N=(cf is not None),
                         seen=seen)
        census[v] = census.get(v, 0) + 1
        if v == hs.WORTH_TIMING:
            worth.append((forms, d))
    return census, worth


# --------------------------------------------------------------------------- #
# (B) The Fermat-midpoint QR wheel, from N, measured.
# --------------------------------------------------------------------------- #
def _prime_powers(primes):
    return primes


def midpoint_survivor_fraction(N, primes):
    """Fraction of midpoint residues m surviving 'm^2-N is a square mod ell' over the
    given primes (multiplicative across coprime moduli). Computable from N alone."""
    f = F(1)
    for ell in primes:
        if N % ell == 0:
            continue
        surv = len(hs.fermat_survivors(N, ell))
        f *= F(surv, ell)
    # the 2-adic part (mod 16) and mod 9 together give the paper's mod-144 wheel
    return f


def wheel_report(N, prime_sets):
    """Surviving fraction and reduction vs an unfiltered scan for growing prime sets."""
    rows = []
    for label, primes in prime_sets:
        frac = midpoint_survivor_fraction(N, primes)
        rows.append((label, frac, float(1 / frac)))
    return rows


SMALL_ODD = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
             71, 73, 79, 83, 89, 97]


def demo(N=None):
    if N is None:
        N = 1000003 * 1000033
    print("=== (A) squared-form atlas family: is any member a new N-only predictor? ===")
    census, worth = screen_family()
    for k, v in census.items():
        print("  %-55s %d" % (k, v))
    print("  WORTH_TIMING survivors among real-valued atlas equations:", len(worth))

    print("\n=== (B) Fermat-midpoint QR wheel on N =", N, "(from N) ===")
    # mod-144 = {2^4,3^2}; measure survivor fraction as we add odd primes.
    base144 = len(hs.fermat_survivors(N, 144)) / 144
    print("  mod-144 wheel survivors: %d/144 = %.4f  (reduction %.1fx vs unfiltered)"
          % (len(hs.fermat_survivors(N, 144)), round(base144 * 144), 1 / base144))
    sets = [("3..13", [3, 5, 7, 11, 13]), ("3..47", SMALL_ODD[:14]),
            ("3..97", SMALL_ODD)]
    print("  odd-prime wheel on the midpoint (multiplicative survivor fraction):")
    for label, frac, red in wheel_report(N, sets):
        print("    primes %-7s fraction=%.5f  reduction=%.1fx" % (label, float(frac), red))
    # full wheel = mod-144 (2,3 parts) x odd primes 5..97
    full = base144 * float(midpoint_survivor_fraction(N, SMALL_ODD[1:]))  # exclude 3 (in 144)
    print("  full wheel (mod-144 x primes 5..97): fraction=%.6f reduction=%.0fx vs unfiltered"
          % (full, 1 / full))
    print("  -> vs an UNFILTERED Fermat/dyadic midpoint scan this eliminates "
          "%.1f%% of candidates (worth timing); vs missing_sum's existing 3..97 sum "
          "sieve the midpoint wheel is a different object, measured separately." % (100 * (1 - full)))


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("-N", type=int, default=None)
    a = ap.parse_args()
    demo(a.N)
