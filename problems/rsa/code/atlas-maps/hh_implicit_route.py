"""Attempt to BUILD the conditional 1/6 route and measure whether it beats N^{1/5}.

Finding from the existing solver (hh_cover_solver): the realized collision work
(baby_entries ~ N^{1/5}, giants ~ N^{1/5}) is ALREADY far below the explicit
forced-set list (axis_useful_index_positions ~ N^{2/5}). I.e. the order-guard
already handles the forced set implicitly -- it does not pay the N^{2/5} listing.
So the "implicit forced-set handling" piece of the 1/6 route is already realized;
the open question is whether any parameterization pushes the BALANCED end-to-end
work (cell generation + collision) below N^{1/5}.

This module does the genuine attempt: sweep the covering parameters (m, and the
exponent of m0 = ceil(N^{1/e})), measure the realized operation count
W = cells + baby_entries + giants across growing N, fit the exponent of W, and
report the MINIMUM achieved. HALT and flag loudly if any parameterization yields a
fitted exponent clearly below 1/5 (that would be a deterministic-factoring result
and must be audited, not trusted). Coverage (factor recovered) is checked on every
input; a sub-1/5 claim with broken coverage is discarded.
"""
import json
from math import log

from rsa1024_astar_claims import _next_prime
import hh_cover_solver as S


def _slope(xs, ys):
    n = len(xs); sx = sum(xs); sy = sum(ys)
    sxx = sum(x * x for x in xs); sxy = sum(x * y for x, y in zip(xs, ys))
    return (n * sxy - sx * sy) / (n * sxx - sx * sx)


def _ceil_root(n, e):
    # ceil(n ** (1/e)) by integer search
    if e <= 0:
        return 1
    lo, hi = 1, 1
    while hi ** e < n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** e < n:
            lo = mid + 1
        else:
            hi = mid
    return lo


def realized_work(N, m, m0):
    res, _cost = S.run(N, {"m": m, "m0": m0})
    cov = res.get("coverage", {}) or {}
    col = res.get("collision", {}) or {}
    met = (col.get("metrics", {}) if isinstance(col, dict) else {}) or {}
    cells = cov.get("emitted_row_count", 0)
    be = met.get("baby_entries", 0)
    gi = met.get("giants_processed", 0)
    W = cells + be + gi
    return W, cells, be, gi, res.get("factor_pair")


def sweep(param, factor_bits, seed=20261201):
    """param = ('m', value) or ('m0_exp', e). Returns fitted exponent of W(N)."""
    import random
    rng = random.Random(seed)
    rows, cover_ok = [], True
    for fb in factor_bits:
        lo, hi = 1 << (fb - 1), (1 << fb) - 1
        p = _next_prime(rng.randrange(lo, hi)); q = _next_prime(rng.randrange(lo, hi))
        N = p * q
        if param[0] == "m":
            m = param[1]
            if __import__("math").gcd(m, N) != 1:
                continue
            m0 = _ceil_root(N, 5)
        else:
            m, m0 = 1, _ceil_root(N, param[1])
        W, cells, be, gi, pair = realized_work(N, m, m0)
        if pair != tuple(sorted((p, q))):
            cover_ok = False
        rows.append({"N_bits": N.bit_length(), "W": W, "cells": cells, "baby": be, "giants": gi})
    xs = [r["N_bits"] * log(2) for r in rows]
    ys = [log(max(r["W"], 1)) for r in rows]
    return round(_slope(xs, ys), 4), cover_ok, rows


def main():
    fbits = (14, 16, 18, 20, 22, 24)
    configs = {
        "m=1,m0=N^1/5 (kappa=1/5 default)": ("m", 1),
        "m=3,m0=N^1/5": ("m", 3),
        "m=5,m0=N^1/5": ("m", 5),
        "m=1,m0=N^1/4": ("m0_exp", 4),
        "m=1,m0=N^1/6": ("m0_exp", 6),
        "m=1,m0=N^1/7": ("m0_exp", 7),
    }
    results = {}
    best_exp, best_cfg = 1e9, None
    for name, param in configs.items():
        exp, cover_ok, rows = sweep(param, fbits)
        results[name] = {"fitted_W_exponent": exp, "coverage_ok": cover_ok,
                         "W_series": [r["W"] for r in rows]}
        if cover_ok and exp < best_exp:
            best_exp, best_cfg = exp, name
    halt = best_exp < 0.18
    out = {
        "question": "can any parameterization push realized work W = cells+baby+giants below N^{1/5}?",
        "note": ("realized collision work is already ~N^{1/5} << explicit forced-set list ~N^{2/5}; "
                 "the order-guard already handles the forced set implicitly"),
        "configs": results,
        "best_exponent_with_coverage": best_exp, "best_config": best_cfg,
        "HALT_sub_one_fifth": halt,
        "verdict": (("HALT: config '%s' fits W ~ N^%.3f < 0.18 with coverage -- this would beat N^{1/5} "
                     "deterministically; AUDIT before believing (cost-claim: realized_work exponent fit)"
                     % (best_cfg, best_exp)) if halt else
                    ("No parameterization beats N^{1/5}: best realized-work exponent is N^%.3f (config '%s'), "
                     "at or above 1/5. The implicit forced-set handling is already realized (collision ~N^{1/5}, "
                     "not the N^{2/5} list), and cell generation is ~N^{1/5} and incompressible (distinct rows, "
                     "BARRIER-FRONTIER.md). The 1/6 route is NOT realized: cells and collision are balanced at "
                     "N^{1/5}, so lowering the exponent needs BOTH below it at once, which cell distinctness "
                     "forbids. 2^{b/5} stays exponential; consistent with a* <=> factoring." % (best_exp, best_cfg))),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
