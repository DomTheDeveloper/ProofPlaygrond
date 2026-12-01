"""GMP-ECM optimal parameter ladder: escalate B1 by target factor size.

Existing solvers (GMP-ECM, and YAFU which drives GMP-ECM) do not run ECM at one
fixed B1. They *escalate*: try a small B1 with the number of curves that is optimal
for a small factor, and only if that fails move to a larger B1 sized for a larger
factor. The optimal (digit size -> B1 -> expected number of curves) schedule is a
published table; this module encodes it and runs the escalation, so our solver
pretests the way GMP-ECM/YAFU do instead of guessing a single B1.

Canonical table (Zimmermann, "Optimal parameters for ECM",
members.loria.fr/pzimmermann/records/ecm/params.html, and "20 years of ECM",
Math. Comp. 79 (2010) 1191-1208). B2 defaults to the engine's stage-two bound
(~100*B1). The curve counts are "expected curves to find a factor of that size":

    digits   B1          ~curves
      20     11,000          86
      25     50,000         214
      30     250,000        430
      35     1,000,000      904
      40     3,000,000    2,350
      45     11,000,000   4,480
      50     43,000,000   7,553

This is a classical parametrization, not a new result; a balanced RSA modulus is
still out of reach because its factors are hundreds of digits.
"""
from __future__ import annotations

from math import isqrt
from time import perf_counter

GMP_ECM_LADDER = (
    # (factor digits, B1, expected curves)
    (20, 11_000, 86),
    (25, 50_000, 214),
    (30, 250_000, 430),
    (35, 1_000_000, 904),
    (40, 3_000_000, 2_350),
    (45, 11_000_000, 4_480),
    (50, 43_000_000, 7_553),
)


def _default_ecm():
    """The canonical ECM backend: factor_portfolio.lenstra_ecm, whose nearest-giant
    baby-step/giant-step stage 2 is ~25x faster than the naive stage 2 in ecm.ecm
    (measured). Returns an (factor, stats) adapter over its stage-dict result."""
    from factor_portfolio import lenstra_ecm

    def backend(n, b1, b2, curves, seed=None):
        out = lenstra_ecm(n, b1, b2, curves, seed=seed)
        f = out["factors"][0] if out["factors"] else None
        return f, out
    return backend


def ecm_escalate(n, *, max_digits=40, curve_scale=1.0, b2_ratio=100,
                 time_budget=None, batch=16, ecm_fn=None, seed=0):
    """Run the GMP-ECM ladder on n, cheapest level first.

    Tries each level with digits <= max_digits, spending up to round(expected *
    curve_scale) curves at B1 (and B2 = b2_ratio*B1), in small batches so a
    wall-clock time_budget can stop it between batches. Returns (factor, report):
    factor is a verified proper divisor or None; report records the level reached.
    `ecm_fn(n, b1, b2, curves, seed) -> (factor, stats)` lets any backend be used
    (default: the standard-library ecm.ecm)."""
    n = int(n)
    ecm_fn = ecm_fn or _default_ecm()
    start = perf_counter()
    report = {"method": "ecm_escalate", "levels": [], "factor": None,
              "stopped": "exhausted", "curve_scale": curve_scale}
    for digits, b1, expected in GMP_ECM_LADDER:
        if digits > max_digits:
            break
        want = max(1, round(expected * curve_scale))
        used = 0
        while used < want:
            if time_budget is not None and perf_counter() - start > time_budget:
                report["stopped"] = "time_budget"
                report["levels"].append({"digits": digits, "b1": b1, "curves_used": used})
                report["seconds"] = round(perf_counter() - start, 3)
                return None, report
            take = min(batch, want - used)
            f, _ = ecm_fn(n, b1=b1, b2=b1 * b2_ratio, curves=take, seed=seed + used)
            used += take
            if f is not None and 1 < f < n and n % f == 0:
                report["factor"] = int(f)
                report["levels"].append({"digits": digits, "b1": b1, "curves_used": used})
                report["stopped"] = "factored"
                report["seconds"] = round(perf_counter() - start, 3)
                return int(f), report
        report["levels"].append({"digits": digits, "b1": b1, "curves_used": used})
    report["seconds"] = round(perf_counter() - start, 3)
    return None, report


if __name__ == "__main__":
    import argparse
    import json
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("N", type=int)
    ap.add_argument("--max-digits", type=int, default=40)
    ap.add_argument("--curve-scale", type=float, default=1.0)
    ap.add_argument("--seconds", type=float, default=None)
    args = ap.parse_args()
    factor, report = ecm_escalate(args.N, max_digits=args.max_digits,
                                  curve_scale=args.curve_scale, time_budget=args.seconds)
    print(json.dumps({"factor": factor, "report": report}, indent=1))
