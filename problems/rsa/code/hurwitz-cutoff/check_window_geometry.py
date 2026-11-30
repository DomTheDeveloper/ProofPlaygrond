"""Check the half-sum envelope, projection widths and labelled small products."""

import json
import re
from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

from check_isolation_1000 import fixture as proth_fixture
from verify_cutoff import primes_through


def radical_bounds(square, scale):
    """Enclose scale * sqrt(square) by consecutive integers, exactly."""
    numerator = square.numerator * scale**2
    denominator = square.denominator
    lower = isqrt(numerator // denominator)
    return lower, lower + (lower**2 * denominator != numerator)


def extrema_squared(a, b, n):
    endpoints = [Fraction((a + b)**2 * n), Fraction((2*a + b)**2 * n, 2)]
    if a <= b <= 2*a:
        endpoints.append(Fraction(4*a*b*n))
    return min(endpoints), max(endpoints)


def stride(a, b, n, modulus):
    return 2 * gcd(a + b*n, modulus // 2)


def width_bounds(a, b, n, modulus):
    """Rational interval for the leading count per sqrt(N)."""
    scale = 10**14
    small, large = extrema_squared(a, b, 1)
    small_lo, small_hi = radical_bounds(small, scale)
    large_lo, large_hi = radical_bounds(large, scale)
    denominator = scale * stride(a, b, n, modulus)
    return Fraction(large_lo - small_hi, denominator), Fraction(large_hi - small_lo, denominator)


def curvature_certificates():
    scale = 10**14
    lower = isqrt(isqrt(2 * scale**4))
    assert lower**4 < 2 * scale**4 < (lower + 1)**4
    curvature = (Fraction(lower, scale) - 1)**2
    curvature_hi = (Fraction(lower + 1, scale) - 1)**2
    assert Fraction(3579, 100000) < curvature < curvature_hi < Fraction(3580, 100000)
    rows = []
    for cutoff, a, b in ((3, 2, 3), (5, 1, 1), (7, 5, 7)):
        raw_upper = 2 * width_bounds(a, b, 1, 2)[1]
        assert cutoff * curvature > raw_upper
        rows.append({"first_excluded_a": cutoff, "benchmark": [a, b],
                     "raw_width_upper": str(raw_upper)})
    return {"curvature_lower": str(curvature), "curvature_upper": str(curvature_hi),
            "tail_comparisons": rows}


def verify_projections():
    rows = []
    pairs = [(a, b) for a in range(1, 33) for b in range(1, 33) if gcd(a, b) == 1]
    for modulus in (2, 4, 8):
        for n in range(1, modulus, 2):
            for a, b in pairs:
                images = {(a*p + b*q) % modulus for p in range(1, modulus, 2)
                          for q in range(1, modulus, 2) if p*q % modulus == n}
                step = stride(a, b, n, modulus)
                assert images == {s for s in range(modulus) if (s - a - b*n) % step == 0}
            for ordered in (False, True):
                eligible = [pair for pair in pairs
                            if not ordered or pair[1] <= pair[0] or pair[1] >= 2*pair[0]]
                winner = (1, 1)
                if not ordered and modulus == 2:
                    winner = (2, 3)
                if not ordered and modulus == 8 and n % 4 == 1:
                    winner = (5, 7)
                lower, upper = width_bounds(*winner, n, modulus)
                other_lower = min(width_bounds(*pair, n, modulus)[0]
                                  for pair in eligible if pair != winner)
                assert upper < other_lower
                rows.append({
                    "modulus": modulus, "n_residue": n, "order_required": ordered,
                    "pairs_compared": len(eligible), "winner": list(winner),
                    "stride": stride(*winner, n, modulus),
                    "leading_coefficient_enclosure": [str(lower), str(upper)],
                })
    return rows


def labelled_count(a, b, q, p):
    n = q*p
    small, large = extrema_squared(a, b, n)
    low = radical_bounds(small, 1)[1]
    high = radical_bounds(large, 1)[0]
    step = stride(a, b, n, 8)
    first = low + (a + b*n - low) % step
    actual = a*p + b*q
    assert first <= actual <= high and (actual - first) % step == 0
    assert actual**2 - 4*a*b*n == (a*p - b*q)**2
    return (high - first) // step + 1


def verify_known_products():
    primes = primes_through(2000)
    summaries = {k: {"pairs": 0, "standard_values": 0, "selected_values": 0,
                     "shorter": 0, "equal": 0, "longer": 0} for k in (1, 3)}
    for q in primes:
        if not 101 <= q <= 1000:
            continue
        for p in primes:
            if p <= q:
                continue
            if p > 2*q:
                break
            n = p*q
            u = (p + q) // 2
            assert n <= u**2 and 8*u**2 <= 9*n
            residue = n % 4
            row = summaries[residue]
            usual = labelled_count(1, 1, q, p)
            chosen = labelled_count(5, 7, q, p) if residue == 1 else usual
            row["pairs"] += 1
            row["standard_values"] += usual
            row["selected_values"] += chosen
            if chosen < usual:
                row["shorter"] += 1
            elif chosen > usual:
                row["longer"] += 1
            else:
                row["equal"] += 1
    return summaries


def large_labelled_controls():
    q, p, n = proth_fixture()
    examples = [("proth-1000", n, p, q)]
    source = Path(__file__).resolve().parents[2] / "artifacts/signed-midpoints/Eight-2048-bit-Factorizations.txt"
    pattern = r"^([a-z-]+) +\[[a-f0-9]+\]\nN = (\d+)\np = (\d+)\nq = (\d+)$"
    records = re.findall(pattern, source.read_text(), flags=re.MULTILINE)
    assert len(records) == 8 and len({row[0] for row in records}) == 8
    for label, n, p, q in records:
        assert int(n).bit_length() == 2048
        examples.append((label, int(n), int(p), int(q)))
    rows = []
    for label, n, p, q in examples:
        assert n == p*q and 2 < q < p <= 2*q and n % 2 == 1
        pair = (5, 7) if n % 4 == 1 else (1, 1)
        usual = labelled_count(1, 1, q, p)
        chosen = labelled_count(*pair, q, p)
        rows.append({"label": label, "product_bits": n.bit_length(), "n_mod_4": n % 4,
                     "usual_count": usual, "selected_coefficients": list(pair),
                     "selected_count": chosen,
                     "usual_bisection_depth": (usual - 1).bit_length(),
                     "selected_bisection_depth": (chosen - 1).bit_length()})
    return rows


def main():
    p, q = 157, 79
    u, n = (p + q) // 2, p*q
    assert 25*u**2 > 28*n and 8*u**2 <= 9*n
    with localcontext() as ctx:
        ctx.prec = 32
        c = Decimal(2).sqrt()
        usual = (3/c - 2)/4
        tilted = (17/c - 2*Decimal(35).sqrt())/8
        gain = 100*(1 - tilted/usual)
        bits = (usual/tilted).ln() / Decimal(2).ln()
        shrink = {}
        for ratio in map(Decimal, ("2", "1.5", "1.1")):
            shrink[str(ratio)] = str((ratio + 1)/(2*ratio.sqrt()) - 1)
    return {
        "counterexample_to_28_over_25": {"q": q, "p": p, "n": n, "half_sum": u,
                                         "squared_relative_height": str(Fraction(u*u, n))},
        "half_sum_width_per_sqrt_n_by_ratio": shrink,
        "mod8_gain_for_n_1_mod4_percent": str(gain),
        "mod8_log2_list_ratio": str(bits),
        "curvature_certificates": curvature_certificates(),
        "projection_check_max_coefficient": 32,
        "projection_checks": verify_projections(),
        "known_products_101_le_q_le_1000": verify_known_products(),
        "large_labelled_controls": large_labelled_controls(),
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
