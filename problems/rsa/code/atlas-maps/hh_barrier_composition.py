"""Nail the compressed-row frontier -- honestly, and only as far as is provable.

What CAN be pinned down (and is, here):
  (A) Listing-model lower bound. The covering cells number Theta(N^{1/5}) and the
      DISTINCT rows (a,b) number Theta(N^{1/5}) TOO -- the dedup ratio is a
      constant, not shrinking -- so no deduplication/compression reduces the
      representation below N^{1/5} in any model that must touch each distinct row.
  (B) Composition optimum. The explicit charge max{N^kappa, N^{1/2-3kappa/2}} is
      minimized at kappa=1/5 -> N^{1/5}. (Verified by search over kappa.)

What CANNOT be claimed (and is NOT):
  * Unconditional impossibility of sub-N^{1/5} FACTORING. That would be a
    deterministic factoring lower bound -- a famous open problem (we do not even
    know factoring is not in P). GNFS already factors in L[1/3] << 2^{b/5}, i.e.
    it BEATS N^{1/5} by a completely different (sieve) route. The HH barrier is a
    statement about THIS covering method's listing cost, not about factoring.
  * That the conditional 1/6 route (compressed cells + implicit forced-set
    collision; ROUTE-PAST-ONE-FIFTH.md) is impossible. It is unbuilt, and
    proving it impossible is out of reach for the same reason.

So the frontier is nailed to a single, precisely stated open question, and the
listing-model barrier is shown robust to deduplication -- not more, not less.
"""
import json
from math import log

from hh_coverage import ceil_nth_root
from rsa1024_astar_claims import _next_prime
import hh_cell_generator as G


def _slope(xs, ys):
    n = len(xs); sx = sum(xs); sy = sum(ys)
    sxx = sum(x * x for x in xs); sxy = sum(x * y for x, y in zip(xs, ys))
    return (n * sxy - sx * sy) / (n * sxx - sx * sx)


def distinct_row_scaling(factor_bits=(16, 18, 20, 22, 24, 26), seed=5):
    """Listing-model bound: distinct (a,b) rows scale like the cell count (both
    ~N^{1/5}); dedup is a constant factor, not an exponent gain. HALT if the
    distinct-row exponent falls clearly below the cell exponent."""
    import random
    rng = random.Random(seed)
    rows = []
    for fb in factor_bits:
        lo, hi = 1 << (fb - 1), (1 << fb) - 1
        p = _next_prime(rng.randrange(lo, hi)); q = _next_prime(rng.randrange(lo, hi))
        N = p * q
        r = G.measure(N, m=1, m0=ceil_nth_root(N, 5), max_cells=600000)
        if "distinct_ab" not in r:
            continue
        rows.append({"N_bits": N.bit_length(), "cells": r["cells_total"],
                     "distinct_ab": r["distinct_ab"], "distinct_sig_modL": r["distinct_signatures_mod_L"],
                     "dedup_ratio_ab_over_cells": round(r["distinct_ab"] / r["cells_total"], 3)})
    xs = [row["N_bits"] * log(2) for row in rows]
    kap_cells = _slope(xs, [log(row["cells"]) for row in rows])
    kap_ab = _slope(xs, [log(row["distinct_ab"]) for row in rows])
    halt = kap_ab < kap_cells - 0.05        # dedup shrinking the exponent would be a floor-beat
    return {"rows": rows, "fitted_cell_exponent": round(kap_cells, 4),
            "fitted_distinct_row_exponent": round(kap_ab, 4),
            "dedup_is_constant_factor_only": not halt,
            "HALT_dedup_beats_exponent": halt,
            "reading": ("distinct rows scale at the SAME ~N^{1/5} rate as cells (dedup ratio ~const), so no "
                        "deduplication reduces the listing representation below N^{1/5}")}


def composition_optimum(step=0.0005):
    """argmin over kappa of the explicit charge max{kappa, 1/2 - 3 kappa/2}."""
    best_k, best_v = None, 1e9
    k = 0.0001
    while k < 1 / 3:
        v = max(k, 0.5 - 1.5 * k)
        if v < best_v:
            best_v, best_k = v, k
        k += step
    return {"charge": "max{N^kappa (cells), N^{1/2-3kappa/2} (axis baby indices)}",
            "argmin_kappa": round(best_k, 4), "min_exponent": round(best_v, 4),
            "equals_one_fifth": abs(best_v - 0.2) < 0.002,
            "conditional_compressed_target": ("1/6, via compressed cell generation + implicit forced-set "
                                              "collision (ROUTE-PAST-ONE-FIFTH.md) -- unbuilt and not claimed")}


def main():
    scaling = distinct_row_scaling()
    comp = composition_optimum()
    out = {
        "listing_lower_bound": scaling,
        "composition_optimum": comp,
        "frontier": {
            "pinned": ["cells = Theta(N^{1/5})", "distinct rows = Theta(N^{1/5}) (dedup is constant-factor)",
                       "explicit charge minimized at kappa=1/5 -> N^{1/5}"],
            "single_open_question": ("realize the conditional 1/6 route (implicit forced-set coverage, unbuilt) "
                                     "OR prove it impossible"),
            "why_unconditional_impossibility_is_out_of_reach": (
                "sub-N^{1/5} deterministic factoring is not ruled out: that would be a factoring lower bound "
                "(open); and GNFS already beats N^{1/5} heuristically via L[1/3]. The barrier bounds THIS "
                "covering method's listing cost, not factoring."),
            "poly_is_impossible": "a* <=> factoring forbids any POLY-time covering search (ASTAR-DEEP-DIVE.md)",
        },
        "verdict": (("HALT: distinct-row exponent %.3f << cell exponent %.3f -- dedup appears to beat the "
                     "listing floor, audit immediately" % (scaling["fitted_distinct_row_exponent"],
                                                           scaling["fitted_cell_exponent"]))
                    if scaling["HALT_dedup_beats_exponent"] else
                    ("Listing-model barrier is robust to deduplication: distinct rows scale as N^%.3f, the same "
                     "rate as cells (N^%.3f), so compression stays a constant factor. The explicit optimum is "
                     "kappa=1/5 -> N^{1/5}. The frontier is a single open question (realize/refute the 1/6 route); "
                     "unconditional sub-N^{1/5} impossibility is a factoring lower bound and out of reach, and "
                     "GNFS already beats N^{1/5} by a different method. No exponent improvement is claimed."
                     % (scaling["fitted_distinct_row_exponent"], scaling["fitted_cell_exponent"]))),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
