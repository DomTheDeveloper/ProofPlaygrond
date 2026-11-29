"""Replay the analytic and small end-to-end experiments. Python 3.10+."""

import argparse
import json
from fractions import Fraction
from math import ceil, floor, fsum, isqrt, log, pi, sin
from pathlib import Path

from collision import solve
from midpoint import locate
from prime_window import enclose_product, prime_weights


ROOT = Path(__file__).resolve().parent
DATA = json.loads((ROOT / "inputs.json").read_text())


def class_interval(item, x):
    n = int(item["N"])
    raw, _ = enclose_product(n, x)
    # Isolate h/2 as an integer. Use reference_h only after computing bounds.
    left = max(1, ceil(Fraction(raw.lo)/(2*Fraction(item["Rhi"]))))
    right = floor(Fraction(raw.hi)/(2*Fraction(item["Rlo"])))
    ref = item["reference_h"]
    assert 2*left <= ref <= 2*right
    return {"N": str(n), "h_min_even": 2*left, "h_max_even": 2*right,
            "h_if_unique": 2*left if left == right else None}


def known_regulators():
    results = []
    for x in (4096, 65536):
        rows = [class_interval(item, x) for item in DATA["reference_regulators"]]
        results.append({"X": x, "certified": sum(v["h_if_unique"] is not None for v in rows),
                        "cases": rows})
    return results


def harder_regulators():
    pending = [item for item in DATA["reference_regulators"]
               if class_interval(item, 65536)["h_if_unique"] is None]
    stages = []
    for x in (2**23, 2**24, 2**25):
        if not pending:
            break
        rows = [class_interval(item, x) for item in pending]
        stages.append({"X": x, "cases": rows})
        pending = [item for item, r in zip(pending, rows) if r["h_if_unique"] is None]
    return stages


def full_size():
    n = int(DATA["number15"])
    rows = []
    for x in (65536, 1048576):
        raw, e = enclose_product(n, x)
        lo, hi = Fraction(raw.lo)/2, Fraction(raw.hi)/2
        grid = isqrt(ceil(hi) - floor(lo)) + 1
        rows.append({"X": x, "odd_primes": len(prime_weights(x)), "log_radius": str(e),
                     "hR_interval": list(map(str, raw)),
                     "hR_over_2_grid_stride": str(grid),
                     "hR_over_2_maximum_grid_probes": str(ceil((ceil(hi)-floor(lo))/grid)+1)})
    return rows


def validate_unit(d, interval):
    """Independently replay a narrow collision window looking for the identity."""
    lo, hi = map(Fraction, interval)
    active, first, last, _, _ = locate(d, lo, hi)
    cur = first
    while cur.lo <= last.hi:
        if cur.q == 1 and cur.lo <= hi*active.scale and cur.hi >= lo*active.scale:
            return
        cur = active.forward(cur)
    raise ArithmeticError("no identity in collision window")


def end_to_end():
    cases = [
        (667, 1, 2), (249919, 37, 4), (1034273, 5*59, 8),
        (215291560049347, 1, 2), (53554836153536339, 1, 2),
    ]
    out = []
    for n, m, g in cases:
        for policy in ("arithmetic", "geometric", "adaptive"):
            res = solve(n, m, g, 4096, probe_order=policy)
            validate_unit(m*n, res["multiple"])
            out.append(res)
    return out


def jacobi(a, n):
    a %= n
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        a, n = n, a
        if a % 4 == n % 4 == 3:
            sign = -sign
        a %= n
    return sign if n == 1 else 0


def independent_checks():
    # The finite log-sine character formula is an independent numerical check.
    count = 0
    minimum_margin = float("inf")
    for d in range(3, 1200, 4):
        if any(d % (i*i) == 0 for i in range(2, isqrt(d)+1)):
            continue
        disc = 4*d
        reference = -fsum(jacobi(disc, a)*log(2*sin(pi*a/disc))
                          for a in range(1, disc//2, 2))
        raw, _ = enclose_product(d, 4096)
        margin = min(reference - float(raw.lo), float(raw.hi) - reference)
        if margin <= 0:
            raise ArithmeticError("independent log-sine value outside enclosure")
        minimum_margin = min(minimum_margin, margin)
        count += 1
    return {"cutoff": 4096, "discriminants": count, "min_margin_in_T": minimum_margin}


def probe_estimates():
    out = []
    for x in (4096, 65536):
        wins = losses = unresolved = 0
        for item in DATA["reference_regulators"]:
            raw, _ = enclose_product(int(item["N"]), x)
            lo, hi = map(Fraction, raw)
            quantum = 10**20
            geom = Fraction(isqrt(floor(lo*hi*quantum**2)), quantum)
            arith = (lo + hi) / 2
            # Both estimates lie above or below the midpoint of their separation.
            # With geom <= arith the geometric estimate wins for true T below it.
            divider = (arith + geom) / 2
            true_lo = item["reference_h"] * Fraction(item["Rlo"])
            true_hi = item["reference_h"] * Fraction(item["Rhi"])
            if true_hi < divider:
                wins += 1
            elif true_lo > divider + Fraction(1, 2*quantum):
                losses += 1
            else:
                unresolved += 1
        out.append({"X": x, "geometric_closer": wins, "arithmetic_closer": losses,
                    "unresolved": unresolved})
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("known", "hard", "large", "end-to-end", "check", "ordering"))
    args = parser.parse_args()
    result = {"ordering": probe_estimates, "check": independent_checks,
              "known": known_regulators, "hard": harder_regulators,
              "large": full_size, "end-to-end": end_to_end}[args.mode]()
    print(json.dumps(result, indent=2))
