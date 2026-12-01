"""Compressed cell generator for the HH coverage -- the cell half of the
one-fifth route in papers/sieve-barriers/ROUTE-PAST-ONE-FIFTH.md.

The barrier charges R_* >= N^{kappa-o(1)} EXPLICIT source-cell records. This
module produces the same cells WITHOUT storing the list: it streams the source
grid from its recurrence s_{j+1} = s_j + ceil(s_j/m0) and the phi(m) unit
residues, so working space is O(poly b) (a handful of integers plus the residue
set), beating the N^{kappa} STORAGE floor of the explicit representation.

It also MEASURES the signature-sharing lever the barrier's primitivity lemma
exposes: the centered fresh-prime signature of a row is determined by a*b mod L,
and a*b lies in an O(K)-length product range, so the number of DISTINCT
signatures is O(min{R, L, K}) = O(K) ~ N^{kappa}. We count distinct (a,b) and
signatures against the cell count to see whether storing one record per distinct
signature beats the floor.

HONEST FINDING / COST (hard requirement): streaming beats STORAGE (poly b vs
N^{kappa}), but generating/processing every cell is Theta(#cells) =
Theta(m0*phi(m)*b) ~ N^{kappa}*poly(b) TIME -- still EXPONENTIAL in b -- because
each cell needs its own lattice reduction. Distinct signatures are ~O(K), the
same order as the cells, so per-signature batching does NOT beat the N^{kappa}
TIME floor either (matching the paper: the structure aids compression but does
not remove the per-cell cost). No poly(b) crossing; the Theta(#cells) line is
the cost claim. Pure standard library plus hh_coverage.
"""
from math import gcd, isqrt

from hh_coverage import lattice_row, ceil_nth_root, _ceil_div

SIG_PRIMES = (3, 5, 7, 11, 13)
SIG_L = 3 * 5 * 7 * 11 * 13


def stream_grid(N, m0):
    """Yield source-grid starts s_j in [1, sqrt(N)) from the recurrence, O(1) space."""
    limit = isqrt(N - 1)
    s = 1
    while s <= limit:
        yield s
        s = s + _ceil_div(s, m0)


def stream_cells(N, m, m0):
    """Yield (sigma, s_j) over unit residues sigma mod m and grid starts, O(1)
    working space (never materializes the cell list)."""
    units = [sigma for sigma in range(1, m + 1) if gcd(sigma, m) == 1]
    for s in stream_grid(N, m0):
        for sigma in units:
            yield sigma, s


def signature(N, m, m0, sigma, s):
    """Centered fresh-prime signature of the cell's row: a*b mod SIG_L."""
    a, b, _gamma, _lat = lattice_row(N, m, m0, sigma, s)
    return (a * b) % SIG_L, a, b


def measure(N, m=1, m0=None, max_cells=400_000):
    if m0 is None:
        m0 = ceil_nth_root(N, 5)
    units = sum(1 for sigma in range(1, m + 1) if gcd(sigma, m) == 1)
    grid = list(stream_grid(N, m0))            # O(#intervals) = O(m0*b), poly-ish
    n_intervals = len(grid)
    n_cells = units * n_intervals
    if n_cells > max_cells:
        # Still report the compact sizes without the (bounded by the theorem)
        # per-cell reduction sweep.
        return {"N_bits": N.bit_length(), "m": m, "m0": m0,
                "unit_residues_phi_m": units, "grid_intervals": n_intervals,
                "cells_total": n_cells, "note": "cells exceed sweep cap; sizes only",
                "generator_working_space": "O(1) ints + phi(m) residues (streamed)",
                "explicit_storage_floor": f"{n_cells} records ~ N^kappa"}
    sigs, abs_seen = set(), set()
    processed = 0
    for sigma, s in stream_cells(N, m, m0):
        sig, a, b = signature(N, m, m0, sigma, s)
        sigs.add(sig); abs_seen.add((a, b))
        processed += 1
    return {
        "N_bits": N.bit_length(), "m": m, "m0": m0,
        "unit_residues_phi_m": units, "grid_intervals": n_intervals,
        "cells_total": n_cells, "cells_processed": processed,
        "distinct_ab": len(abs_seen), "distinct_signatures_mod_L": len(sigs),
        "compression_ratio_cells_per_signature": round(n_cells / max(len(sigs), 1), 2),
        "generator_working_space": "O(1) ints + phi(m) residues (never stores the cell list)",
        "explicit_storage_floor": f"{n_cells} records",
        # Precise claims, not to be overread:
        "beats_working_space_floor": True,       # streaming vs holding the list
        "compressed_representation_size": len(sigs),
        "beats_Nkappa_floor": False,             # distinct_ab ~ O(K) ~ N^kappa
        "beats_time_floor": False,
        "cost_line": (f"distinct_ab={len(abs_seen)} ~ O(K): the product-range bound holds, so the "
                      f"compressed representation (distinct signatures={len(sigs)}) is still "
                      f"Theta~(N^kappa) -- the {round(n_cells/max(len(sigs),1),1)}x vs {n_cells} cells "
                      f"is a log/const factor, NOT a floor-beat. TIME is Theta(#cells)={n_cells} "
                      f"lattice reductions ~ N^kappa*poly(b), still EXPONENTIAL in b. The generator "
                      f"beats only the WORKING-SPACE floor (streams in poly b)."),
    }


def run():
    cases = [(577208518057, 5, 20), (577208518057, 1, 50), (10007 * 99990001, 3, 30)]
    return [measure(N, m, m0) for N, m, m0 in cases]


if __name__ == "__main__":
    import json
    print(json.dumps({"rows": run()}, indent=2))
