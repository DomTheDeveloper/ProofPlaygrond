"""Audit the known-product results on the recorded prime-pair populations."""
from math import isqrt

import numpy as np

from .data import map_pairs, write_rows


def roots(values):
    """Vector integer square roots, with exact correction and postcondition."""
    if np.any(values < 0):
        raise ValueError("negative radicand")
    r = np.sqrt(values).astype(np.int64)
    r -= r > values // np.maximum(r, 1)
    r += r + 1 <= values // (r + 1)
    if np.any(r > values // np.maximum(r, 1)) or np.any(r + 1 <= values // (r + 1)):
        raise ArithmeticError("failed integer square-root bound")
    return r


def rounded_audit(p, q, a, b, r, row_id):
    """Verify the two real-root enclosures using integer arithmetic on the census."""
    if (int(r.max()) + 1)**4 > np.iinfo(np.int64).max:
        raise OverflowError("audit discriminant exceeds the census integer width")
    product = p * q
    upper = (r + 1)**2
    discriminant = upper**2 - 4 * a * b * product**2
    d = roots(discriminant)
    ceil_d = d + (d*d != discriminant)
    # Floors of the two positive solutions of a*x^2 + b*N^2/x^2 = upper.
    left = roots((upper - ceil_d) // (2*a))
    right = roots((upper + d) // (2*a))
    radius = roots((2*r + 1) // a) + 1
    distance = np.minimum(np.abs(left - p), np.abs(right - p))
    if np.any(distance > radius):
        raise AssertionError("known larger prime fell outside both norm intervals")
    return dict(id=row_id, a=a, b=b, pairs_checked=len(p),
                monotone_on_balanced_branch=a > b,
                max_nearest_center_distance=int(distance.max()),
                max_certified_radius=int(radius.max()))


def midpoint_baseline(out):
    """Compare an N-only midpoint with the hidden norm on disjoint prime bands."""
    bands = [(0, 500), (500, 2000), (2000, 5000), (5000, 10000)]
    records = [dict(p_min=lo, p_exclusive=hi, pairs=0, within_quarter_power=0)
               for lo, hi in bands]
    for p, q in map_pairs(bands[-1][1]):
        record = next(row for row in records if p < row["p_exclusive"])
        product = p * q
        midpoint = (isqrt(5*product) + isqrt(7*product)) // 2
        target = isqrt(3*p*p + 2*q*q)
        record["pairs"] += 1
        record["within_quarter_power"] += abs(midpoint - target) <= isqrt(isqrt(product))
    for record in records:
        record["pct"] = round(100*record["within_quarter_power"]/record["pairs"], 4)
    write_rows(out / "hint-baseline.csv", records)


POLYNOMIAL_TEMPLATES = {"linear", "quadratic", "mixed", "square packing"}


def classify_hints(rows, audits, out):
    totals = {}
    for row in rows:
        template = row["template"]
        if template in POLYNOMIAL_TEMPLATES:
            conclusion = "polynomial recovery from (N,value)"
        elif template == "integer root":
            conclusion = "rounded-norm recovery from (N,value)"
        elif template == "public modulus":
            conclusion = "redundant given N"
        else:
            conclusion = "unclassified"
        result = totals.setdefault(template, dict(template=template, with_product=conclusion,
                                                  expressions=0, lossless_alone=0))
        result["expressions"] += 1
        result["lossless_alone"] += int(row["lossless"])
    write_rows(out / "hint-classes.csv", list(totals.values()))
    write_rows(out / "rounded-hints.csv", audits,
               ["id", "a", "b", "pairs_checked", "monotone_on_balanced_branch",
                "max_nearest_center_distance", "max_certified_radius"])
    midpoint_baseline(out)
    return dict(polynomial_rows=sum(totals[t]["expressions"] for t in POLYNOMIAL_TEMPLATES if t in totals),
                rounded_rows=len(audits), rounded_pairs_checked=sum(v["pairs_checked"] for v in audits),
                monotone_rounded_rows=sum(v["monotone_on_balanced_branch"] for v in audits))
