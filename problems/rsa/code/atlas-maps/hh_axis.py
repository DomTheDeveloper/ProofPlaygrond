"""Axis-aware routing for the HH coverage -- a prototype of the route analyzed
in papers/sieve-barriers/ROUTE-PAST-ONE-FIFTH.md.

generate_cover already classifies the forced-axis rows (a == 0) and reports
`axis_useful_index_positions`: the ~N^{1/2-3k/2} baby entries that the EXPLICIT
representation must materialize for the forced-axis band, and which the
one-fifth barrier charges. This module demonstrates the alternative the barrier
explicitly leaves open: handle that axis source range by a direct small-factor
search up to T = floor(sqrt(N/K)) instead of materializing the list. It reports
the baby entries avoided and whether the fallback recovers a factor that lies in
the axis-reachable band (q <= T).

This moves the axis handling out of the explicit regime the theorem covers; it
is a COST-STRUCTURE prototype, not a new factoring capability. Balanced RSA
factors are ~sqrt(N) >> T, so neither route reaches them affordably (shown by
the balanced example below). The off-axis rows are left to the existing
collision; implicit compressed-cylinder evaluation of those is NOT implemented
here -- it needs a coverage proof we do not have. Any factor returned is checked
by exact division. Pure standard library plus hh_coverage.
"""
from math import isqrt, log

from hh_coverage import generate_cover, ceil_nth_root


def small_factor_search(N, lo, hi, budget):
    """Bounded trial search for a divisor of N in [max(2,lo), hi].

    Returns (factor or None, divisions_used). Asymptotically a Pollard-Strassen
    product tree finds a factor <= hi in O~(sqrt(hi)) operations; this direct
    O(hi-lo) version is for correctness on modest inputs, and the reported cost
    model below uses the sqrt(T) exponent, not this enumeration count.
    """
    d = max(2, lo)
    divisions = 0
    while d <= hi and divisions < budget:
        divisions += 1
        if N % d == 0:
            return d, divisions
        d += 1
    return None, divisions


def _exp(x, N):
    return round(log(x) / log(N), 4) if x > 1 else 0.0


def axis_aware(N, m, m0, *, small_factor_budget=2_000_000, max_rows=200_000):
    """Compare the explicit axis baby-list cost with the axis-fallback route."""
    K = m * m0
    T = isqrt(N // K)
    cbrt = ceil_nth_root(N, 3)
    cover = generate_cover(N, m=m, m0=m0, max_rows=max_rows, skip_empty=True)
    explicit_axis_baby = cover.metadata.get("axis_useful_index_positions", 0)
    # Axis-aware alternative: a direct small-factor search over [N^{1/3}, T].
    factor, divisions = small_factor_search(N, cbrt, T, small_factor_budget)
    pair = None
    if factor and 1 < factor < N and N % factor == 0:
        pair = tuple(sorted((factor, N // factor)))
    return {
        "N_bits": N.bit_length(), "m": m, "m0": m0, "K": K,
        "T": T, "cube_root_floor": cbrt,
        "axis_rows_a0": cover.metadata.get("axis_a_zero_rows"),
        "explicit_axis_baby_entries": explicit_axis_baby,
        "explicit_axis_exponent": _exp(explicit_axis_baby, N),
        "baby_entries_avoided_by_routing": explicit_axis_baby,
        "axis_fallback_model": "O~(sqrt T) via Pollard-Strassen",
        "axis_fallback_exponent_sqrtT": _exp(isqrt(T), N),
        "fallback_divisions_used": divisions,
        "factor_found_by_fallback": list(pair) if pair else None,
        "note": ("factor in the axis band -> fallback recovers it while avoiding "
                 "the explicit baby list" if pair else
                 "factors above T (off-axis / collision regime) -> fallback does "
                 "not reach them; this is the honest balanced case"),
    }


def run():
    cases = [
        # Balanced-ish: both factors ~7e5 > T, so the fallback does NOT reach them.
        (577208518057, 5, 20, "paper forced-axis example; factors 687473*839609 > T"),
        # Unbalanced: q = 10007 lies in [N^{1/3}, T], so the fallback recovers it.
        (10007 * 99990001, 1, 50, "small factor 10007 in the axis band"),
        (10007 * 99990001, 3, 30, "same N, different K"),
    ]
    out = []
    for N, m, m0, label in cases:
        r = axis_aware(N, m, m0)
        r["label"] = label
        out.append(r)
    return out


def check():
    """Self-check: the unbalanced cases recover a verified axis-band factor while
    the balanced paper example does not, and the sqrt(T) axis-fallback exponent
    is below the explicit baby-list exponent in every case. (At 40 bits the
    o(1) terms are large, so the exponents are illustrative, not asymptotic.)"""
    results = run()
    assert results[0]["factor_found_by_fallback"] is None, results[0]
    for r in results[1:]:
        fp = r["factor_found_by_fallback"]
        assert fp and fp[0] * fp[1] == 10007 * 99990001, r
    for r in results:
        assert r["axis_fallback_exponent_sqrtT"] < r["explicit_axis_exponent"], r
    return {"status": "axis-aware prototype checks passed", "cases": results}


if __name__ == "__main__":
    import json
    print(json.dumps(check(), indent=2))
