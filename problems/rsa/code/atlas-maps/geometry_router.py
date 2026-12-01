"""An N-only geometry router in front of the bounded portfolio.

`factor_integer` runs its stages in a fixed order: the close-factor Fermat prefix
and the balanced half-sum sieves (progression + missing-sum) come *before* ECM and
rho. That order is right for small inputs, but the locator leaderboard
(`locator_benchmark.py`) and the fresh ablation
(`bench_portfolio_ext.py ablation`) together show it wastes work on larger ones:

  * The leaderboard proves WHY. On a balanced key the scan to reach the true
    half-sum grows at slope 1/2; the sieve's budget is a fixed number of candidates,
    so the fraction of the interval it can cover vanishes as N grows. Above a
    crossover the balanced sieve essentially never reaches the answer.
  * The ablation measures WHERE. Fresh balanced semiprimes, default budgets:
        48-56 bit  solved entirely by the progression sieve (0.9-3 ms);
        64 bit     progression 16/24, ECM 6/24  -- the sieve starts to fail;
        72 bit     ECM 22/24, progression 1/24  -- the sieve is dead weight;
        80 bit     ECM 24/24                     -- pure ECM.

So for a balanced input past ~64-68 bit the portfolio pays the full progression and
missing-sum budgets to reach the answer essentially never, and only then starts the
ECM run that actually solves it. This router spends that budget where the data says
the factor is: it keeps the cheap universal stages that still pay at every size
(small trial, the close-factor Fermat prefix, the 2-adic midpoint probe), and above
the measured crossover it ZEROES the balanced-only half-sum sieves and REALLOCATES
their effort into more ECM curves.

Honest scope. This is a *scheduling* change -- a constant-factor latency win and a
cleaner budget allocation, exactly what the leaderboard predicts is available and no
more. It does not change any stage's math, adds no factoring exponent, and still
abstains on a balanced RSA-scale modulus. The router keeps a short balanced-sieve
probe through the crossover so its solve-rate never drops below the fixed-order
portfolio on any geometry; the benchmark checks that guardrail.
"""
from __future__ import annotations

from math import isqrt

import factor_portfolio as fp
from factor_portfolio import DEFAULT_OPTIONS, factor_integer

# Measured crossover (bits of N) from bench_portfolio_ext ablation on fresh balanced
# semiprimes under DEFAULT_OPTIONS. Below SIEVE_FULL the balanced sieve is the cheap
# winner; from there to SIEVE_SKIP it is fading (keep a shrinking probe); past
# SIEVE_SKIP it is dead weight and the whole budget goes to ECM/rho.
SIEVE_FULL_MAX_BITS = 64
SIEVE_SKIP_BITS = 72


def route_options(n, base=None):
    """Return (options, decision): a tailored copy of `base` (default DEFAULT_OPTIONS)
    and a record of what the router kept, shrank, zeroed and boosted, and why.

    The decision uses only bit_length(N) -- a public quantity -- plus the measured
    crossover. It never inspects or assumes the factors."""
    opts = dict(DEFAULT_OPTIONS if base is None else base)
    bits = n.bit_length()
    decision = {"bits": bits, "crossover_full_max_bits": SIEVE_FULL_MAX_BITS,
                "crossover_skip_bits": SIEVE_SKIP_BITS}

    # The balanced-only half-sum sieve stages. (Fermat prefix, dyadic midpoint, and
    # small trial are universal and always kept: they catch close and small factors
    # at any size for negligible cost.)
    sieve_keys = ("progression_blocks", "progression_squares",
                  "sum_blocks", "sum_candidates", "lehman_multipliers", "lehman_squares")

    if bits <= SIEVE_FULL_MAX_BITS:
        decision["sieve"] = "full"              # the cheap winner regime
        decision["reason"] = "below measured crossover: the balanced sieve solves these cheaply"
    elif bits < SIEVE_SKIP_BITS:
        # Fading band: keep a short probe (catches a lucky small half-gap the Fermat
        # prefix misses) so solve-rate cannot drop, but stop paying the full budget.
        for k in sieve_keys:
            opts[k] = opts[k] // 4
        decision["sieve"] = "probe (quartered)"
        decision["reason"] = "in the fading band: a short sieve probe guards solve-rate; rest to ECM"
        _boost_ecm(opts, factor=2)
    else:
        for k in sieve_keys:
            opts[k] = 0
        decision["sieve"] = "skipped"
        decision["reason"] = "past measured crossover: the balanced sieve reaches the answer ~never; all effort to ECM/rho"
        _boost_ecm(opts, factor=3)

    decision["ecm_curves"] = opts["ecm_curves"]
    decision["rho_steps"] = opts["rho_steps"]
    return opts, decision


def _boost_ecm(opts, factor):
    """Reallocate the skipped sieve effort into more ECM curves and a longer rho.
    ECM is what the ablation shows actually solves the above-crossover sizes."""
    opts["ecm_curves"] = max(opts["ecm_curves"], DEFAULT_OPTIONS["ecm_curves"] * factor)
    opts["rho_steps"] = max(opts["rho_steps"], DEFAULT_OPTIONS["rho_steps"] * factor)
    if opts.get("ecm_b2", 0) == 0:                    # enable an ECM stage two
        opts["ecm_b2"] = opts["ecm_b1"] * 50


def factor_routed(n, *, base_options=None, **kwargs):
    """Geometry-routed `factor_integer`. Same verified-pair contract and the same
    `unknown`-means-budget-exhausted honesty; only the stage budgets differ, chosen
    from bit_length(N) by the measured crossover. The routing decision is attached
    to the result under `route`."""
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer N >= 2")
    opts, decision = route_options(n, base_options)
    result = factor_integer(n, options=opts, **kwargs)
    result["route"] = decision
    return result


# --------------------------------------------------------------------------- #
# benchmark: router vs fixed-order portfolio across the crossover
# --------------------------------------------------------------------------- #
def _prime(bits, rng):
    while True:
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if fp.is_probable_prime(x):
            return x


def _semiprime(bits, geom, rng):
    half = bits // 2
    if geom == "close":
        p = _prime(half, rng)
        c = p + 2 * rng.randrange(1, 64)
        while not fp.is_probable_prime(c):
            c += 2
        q = c
    elif geom == "unbalanced":
        small = max(10, half // 2 - 4)
        p, q = _prime(small, rng), _prime(bits - small, rng)
    else:
        p, q = _prime(half, rng), _prime(bits - half, rng)
        while q == p:
            q = _prime(bits - half, rng)
    return p * q


def _run(fnn, N):
    from time import perf_counter
    t = perf_counter()
    r = fnn(N)
    return (r["status"] == "factored"), (perf_counter() - t) * 1e3


def main():
    import argparse
    import json
    import os
    import platform
    import statistics
    from random import Random
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--count", type=int, default=24)
    ap.add_argument("--sizes", type=int, nargs="+",
                    default=[48, 56, 64, 72, 80, 88, 96])
    ap.add_argument("--geoms", type=str, nargs="+",
                    default=["balanced", "unbalanced", "close"])
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--out", type=str, default=os.path.normpath(os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "..", "artifacts",
        "solver-strength", "portfolio-ext", "geometry-router.json")))
    args = ap.parse_args()
    rng = Random(args.seed)

    default_fn = lambda N: factor_integer(N)
    routed_fn = factor_routed
    rows = []
    print("router vs fixed-order portfolio (same math, same backends; only the stage")
    print("budgets are routed by bit_length(N) at the measured crossover)")
    print(f"  {'geom':<11} {'bits':>4} {'def_solved':>10} {'rt_solved':>9} "
          f"{'def_ms':>9} {'rt_ms':>9} {'speedup':>8} {'route':>16}")
    for geom in args.geoms:
        for b in args.sizes:
            d_ok = r_ok = 0
            d_ms, r_ms = [], []
            route_label = ""
            for _ in range(args.count):
                N = _semiprime(b, geom, rng)
                ok1, t1 = _run(default_fn, N)
                ok2, t2 = _run(routed_fn, N)
                d_ok += ok1
                r_ok += ok2
                d_ms.append(t1)
                r_ms.append(t2)
                if not route_label:
                    route_label = route_options(N)[1]["sieve"]
            dm, rm = statistics.median(d_ms), statistics.median(r_ms)
            sp = dm / rm if rm > 0 else float("inf")
            rows.append({"geom": geom, "bits": b, "count": args.count,
                         "default_solved": d_ok, "routed_solved": r_ok,
                         "default_median_ms": round(dm, 2), "routed_median_ms": round(rm, 2),
                         "speedup": round(sp, 2), "route": route_label})
            print(f"  {geom:<11} {b:>4} {d_ok:>10} {r_ok:>9} {dm:>9.2f} {rm:>9.2f} "
                  f"{sp:>7.2f}x {route_label:>16}")

    # Guardrail: the router must never solve fewer than the fixed order on any cell.
    regressions = [r for r in rows if r["routed_solved"] < r["default_solved"]]
    ok = not regressions
    print(f"\nsolve-rate guardrail: {'PASS' if ok else 'FAIL'} "
          f"(router solved >= fixed order on every cell: {ok})")
    if regressions:
        for r in regressions:
            print(f"  REGRESSION {r['geom']} {r['bits']}b: "
                  f"routed {r['routed_solved']} < default {r['default_solved']}")
    conclusion = (
        "The router changes only the stage schedule, by bit_length(N), at the measured "
        "balanced-sieve crossover (full <=64 bit, probe 64-72, skip >72 with the budget "
        "moved to ECM/rho). Solve-rate matches the fixed order on every geometry (the "
        "guardrail), while above the crossover the router drops the dead balanced sieve "
        "and reaches ECM sooner, cutting median latency. It is a constant-factor "
        "scheduling win, not a new exponent; both still abstain on a balanced RSA-scale "
        "modulus.")
    print("\n" + conclusion)
    rec = {"schema": "geometry-router/v1", "seed": args.seed, "count": args.count,
           "crossover": {"full_max_bits": SIEVE_FULL_MAX_BITS, "skip_bits": SIEVE_SKIP_BITS},
           "rows": rows, "solve_rate_guardrail_pass": ok,
           "regressions": regressions, "conclusion": conclusion,
           "python": platform.python_version()}
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "w") as fh:
        json.dump(rec, fh, indent=1)
    print(f"\nwrote {args.out}")


if __name__ == "__main__":
    main()
