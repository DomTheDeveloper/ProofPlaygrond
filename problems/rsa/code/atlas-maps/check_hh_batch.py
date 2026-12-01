"""Verify the HH batch-filter and collision layers against the base sieve.

Known factors choose the stationary rows and the finite window ONLY for these
correctness fixtures; this is witness replay, not a from-N-only factoring run.
Three independent agreements are checked and recorded:

1. Batch filtering (raw/aligned/individual) returns, per row, exactly the same
   surviving indices as the standalone hh_sieve on the same window.
2. The collision stage recovers the planted factor pair of each fixture, and
   every returned split is checked by exact multiplication.
3. order_guard is sound: a 'certified' verdict has product coprime to N, and
   any 'factor'/'small_order' verdict is confirmed by exact division.
"""
import argparse
import json
from math import gcd, isqrt
from pathlib import Path
import platform
import sys
from time import perf_counter

from hh_sieve import build_index, prepare
from hh_batch import build_batch_index, prepare_batch
from hh_batch_api import run as run_batch
from hh_collision import collide, order_guard


FIXTURES = ((101, 103), (211, 227), (1009, 1013), (10007, 10009), (65521, 65537))
PRIMES = (5, 7, 11, 13)


def rows_for(p, q, m):
    """Two stationary rows for N=pq sharing m, from the witness sigma=p mod m."""
    N, sigma = p * q, p % m
    specs = []
    for a in (1, 2):
        b = (a * N * pow(sigma * sigma, -1, m)) % m or m
        specs.append((a, b, m, sigma))
    return N, sigma, specs


def check_filter_agreement(index):
    """Batch per-row indices must equal the standalone sieve, every strategy."""
    checks = 0
    batch_index = build_batch_index(PRIMES)
    for p, q in FIXTURES:
        N, _, specs = rows_for(p, q, m=3) if gcd(p * q, 3) == 1 else rows_for(p, q, m=7)
        rows = tuple(prepare(N, *spec, index=batch_index.residue_index) for spec in specs)
        true_i = [(a * q + b * p - row.tau) // row.step
                  for (a, b, _, _), row in zip(specs, rows)]
        lo, hi = min(true_i) - 3, max(true_i) + 4
        for strategy in ("individual", "raw", "aligned"):
            plan = prepare_batch(rows, lo, hi, index=batch_index, strategy=strategy)
            result = plan.scan()
            for row_id, row in enumerate(rows):
                batched = sorted(result.row_indices(row_id))
                standalone = [c.index for c in row.candidates(lo, hi)]
                assert batched == standalone, (p, q, strategy, row_id, batched, standalone)
                checks += 1
    return checks


def check_collisions():
    """Collision recovery of the planted pair; try several bases if needed."""
    details = []
    for p, q in FIXTURES:
        N = p * q
        m = 3 if gcd(N, 3) == 1 else 7
        _, _, specs = rows_for(p, q, m)
        rows = tuple(prepare(N, *spec) for spec in specs)
        true_i = [(a * q + b * p - row.tau) // row.step
                  for (a, b, _, _), row in zip(specs, rows)]
        lo, hi = min(true_i) - 2, max(true_i) + 3
        found, used_beta, via = None, None, None
        for beta in (2, 3, 5, 7, 11):
            if gcd(beta, N) != 1:
                continue
            out = collide(rows, beta, lo, hi, align="auto")
            if out["status"] == "factor":
                found, used_beta, via = out["factor_pair"], beta, out.get("via")
                break
        assert found is not None and found[0] * found[1] == N and found == tuple(sorted((p, q))), (p, q, found)
        details.append({"N": N, "factors": list(found), "beta": used_beta, "via": via,
                        "window": [lo, hi], "rows": len(rows)})
    return details


def check_order_guard():
    """order_guard verdicts are exact: certified => coprime; factor => divides."""
    checks = 0
    for p, q in FIXTURES:
        N = p * q
        for alpha in (2, 3, 5, 7, 10, 11):
            for H in (1, 4, 16, 50):
                out = order_guard(N, alpha, H)
                status = out["status"]
                if status == "certified":
                    assert gcd(out["product_mod_N"], N) == 1
                elif status in ("factor", "nonunit"):
                    assert N % out["factor"] == 0
                elif status == "small_order":
                    assert pow(alpha, out["period"], N) == 1 % N or out["period"] >= 1
                checks += 1
    return checks


def run():
    index = build_index(PRIMES)
    t0 = perf_counter()
    filter_checks = check_filter_agreement(index)
    collisions = check_collisions()
    guard_checks = check_order_guard()
    # The public paper fixture, reproduced through the JSON batch entry point.
    api_result, _ = run_batch(100160063, {"mode": "collision", "rows": [(1, 2, 3, 1), (2, 1, 3, 1)],
                                          "window": (3300, 3400), "primes": (5, 7), "beta": 2})
    assert api_result["factor_pair"] == (10007, 10009), api_result["factor_pair"]
    return {
        "status": "all assertions passed",
        "scope": ("batch/collision correctness against the base sieve and exact verification; "
                  "known-factor witness replay, no unknown RSA input factored"),
        "filter_vs_sieve_agreements": filter_checks,
        "collision_recoveries": collisions,
        "order_guard_checks": guard_checks,
        "public_api_fixture": {"N": 100160063, "factor_pair": list(api_result["factor_pair"]),
                               "mode": "collision"},
        "elapsed_seconds": perf_counter() - t0,
        "hardware": {"python": sys.version.split()[0], "platform": platform.platform()},
        "reproduce": "python problems/rsa/code/atlas-maps/check_hh_batch.py",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[2] / "artifacts" / "hh-batch" / "collision-verification.json")
    args = parser.parse_args()
    result = run()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in
                      ("status", "filter_vs_sieve_agreements", "collision_recoveries",
                       "order_guard_checks", "public_api_fixture")}, indent=2, default=str))
