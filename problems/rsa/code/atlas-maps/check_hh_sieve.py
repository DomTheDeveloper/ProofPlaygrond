"""Reproduce exact local checks and a declared finite witness-replay cohort.

Known factors select stationary rows/windows ONLY for this correctness fixture.
This experiment is not a from-N-only factoring benchmark.  No timing projection
to RSA-sized attacks or empirical asymptotic exponent is made.
"""

import argparse
import json
from math import gcd, isqrt
import os
from pathlib import Path
import platform
import sys
from time import perf_counter
import tracemalloc

from hh_sieve import build_index, cost_record, prepare, weighted_residue_mask


def lucas_lehmer(exponent):
    """Deterministic primality certificate check for these Mersenne fixtures."""
    if exponent == 2:
        return True
    if exponent < 2 or any(exponent % d == 0 for d in range(2, isqrt(exponent) + 1)):
        return False
    modulus, s = (1 << exponent) - 1, 4
    for _ in range(exponent - 2):
        s = (s * s - 2) % modulus
    return s == 0


def check_local_masks(index):
    count = degenerate = 0
    for ell in index.flags:
        pairs = {n: [] for n in range(ell)}
        for x in range(ell):
            for y in range(ell):
                pairs[x * y % ell].append((x, y))
        for n in range(ell):
            for a in range(ell):
                for b in range(ell):
                    expected = bytearray(ell)
                    for x, y in pairs[n]:
                        expected[(a * y + b * x) % ell] = 1
                    assert weighted_residue_mask(n, a, b, ell, index) == bytes(expected)
                    count += 1
                    degenerate += int(a * b * n % ell == 0)
    return {"local_masks_compared": count, "degenerate_masks_compared": degenerate}


def check_redundancy(index):
    rows = candidate_checks = skipped_checks = 0
    for m in (1, 3, 5, 6, 7, 9, 10, 15, 21, 30, 35, 49, 105):
        for sigma in range(m):
            if gcd(sigma, m) != 1:
                continue
            for n in (15, 77, 143, 221, 9797):
                if gcd(n, m) != 1:
                    continue
                for a in (-m, -3, -1, 1, 2, m):
                    base = 0 if m == 1 else (a * n * pow(sigma * sigma, -1, m)) % m
                    for b in (base + m, base - m):
                        row = prepare(n, a, b, m, sigma, index)
                        rows += 1
                        for i in (-3, -1, 0, 2, 5):
                            u = row.tau + row.step * i
                            assert (u * u - 4 * a * b * n) % row.step == 0
                            candidate_checks += 1
                            for ell in row.skipped_primes:
                                assert weighted_residue_mask(n, a, b, ell, index)[u % ell]
                                skipped_checks += 1
    return {"stationary_rows": rows, "redundancy_candidate_checks": candidate_checks,
            "skipped_prime_checks": skipped_checks}


def check_recovery():
    empty = build_index(())
    checks = 0
    for n in (15, 49, 77, 143):
        factors = [(d, n // d) for d in range(2, n) if n % d == 0]
        for a in (-5, -2, -1, 1, 3, 7):
            for b in (-5, -2, -1, 1, 3, 7):
                row = prepare(n, a, b, index=empty)
                expected = {a * q + b * p: tuple(sorted((p, q))) for p, q in factors}
                for u in range(-200, 201):
                    assert row.recover(u) == expected.get(u)
                    checks += 1
    return {"exact_recovery_oracle_checks": checks}


def counterexample(index):
    r1 = prepare(77, 1, 2, 3, 1, index)
    r2 = prepare(77, 1, 11, 3, 1, index)
    i = 2
    u1, u2 = r1.tau + r1.step * i, r2.tau + r2.step * i
    assert u1 == 1 * 11 + 2 * 7 == 25
    assert dict(r1.masks)[5][u1 % 5] == 1
    assert dict(r2.masks)[5][u2 % 5] == 0
    reverse_i = 9
    reverse_u = r2.tau + r2.step * reverse_i
    assert reverse_u == 88
    assert dict(r1.masks)[5][reverse_u % 5] == 0
    assert dict(r2.masks)[5][reverse_u % 5] == 1
    assert r2.recover(reverse_u) == (7, 11)
    return {"N": 77, "m": 3, "sigma": 1, "fresh_prime": 5, "baby_index": i,
            "row_accept": {"a": 1, "b": 2, "tau": r1.tau, "u": u1},
            "row_reject": {"a": 1, "b": 11, "tau": r2.tau, "u": u2},
            "reverse_witness": {"baby_index": reverse_i, "u": reverse_u,
                                "row_A_rejects": True, "row_B_recovers": [7, 11]},
            "meaning": "Reusing the second row's baby mask on the first discards its true witness."}


def hardware():
    cpu = None
    info = Path('/proc/cpuinfo')
    if info.exists():
        cpu = next((line.split(':', 1)[1].strip() for line in info.read_text().splitlines()
                    if line.startswith('model name')), None)
    return {"cpu_exposed_to_process": cpu, "logical_cpus": os.cpu_count(),
            "platform": platform.platform(), "python": sys.version,
            "timing": "perf_counter wall seconds, one process, one measured pass",
            "memory": "tracemalloc Python allocations; excludes interpreter/native/RSS memory"}


def run():
    fixture_pairs = ((7, 13), (13, 17), (17, 19), (31, 61), (61, 89),
                     (89, 107), (107, 127), (127, 521), (521, 607),
                     (607, 1279), (1279, 2203))
    t0 = perf_counter()
    exponents = sorted({e for pair in fixture_pairs for e in pair})
    assert all(lucas_lehmer(e) for e in exponents)
    fixture_seconds = perf_counter() - t0
    tracemalloc.start()
    t0 = perf_counter()
    index = build_index()
    elapsed = {"build": perf_counter() - t0, "setup": 0.0, "query": 0.0, "verify": 0.0}
    details = []
    for k, (ep, eq) in enumerate(fixture_pairs):
        p, q = (1 << ep) - 1, (1 << eq) - 1
        n, m, a = p * q, 30, 1 if k % 2 == 0 else -1
        sigma = p % m
        b = (a * n * pow(sigma * sigma, -1, m)) % m
        if k % 3 == 0:
            b -= m
        u = a * q + b * p
        t0 = perf_counter()
        row = prepare(n, a, b, m, sigma, index)
        elapsed["setup"] += perf_counter() - t0
        assert (u - row.tau) % row.step == 0
        true_i = (u - row.tau) // row.step
        lo, hi = true_i - 128, true_i + 129
        t0 = perf_counter()
        candidates = list(row.candidates(lo, hi))
        query_seconds = perf_counter() - t0
        elapsed["query"] += query_seconds
        t0 = perf_counter()
        recovered = [(c, row.recover(c.u)) for c in candidates]
        assert any(c.u == u and answer == tuple(sorted((p, q))) for c, answer in recovered)
        for _, answer in recovered:
            if answer is not None:
                assert answer[0] > 1 and answer[0] * answer[1] == n
        verify_seconds = perf_counter() - t0
        elapsed["verify"] += verify_seconds
        details.append({"N_bits": n.bit_length(), "mersenne_exponents": [ep, eq],
                        "N_decimal": str(n), "a": a, "b": b, "m": m, "sigma": sigma,
                        "tau": row.tau, "i_start": str(lo), "i_stop": str(hi),
                        "indices_scanned": hi - lo, "survivors": len(candidates),
                        "successful_exact_recoveries": sum(v is not None for _, v in recovered),
                        "query_seconds": query_seconds, "verify_seconds": verify_seconds,
                        "skipped_primes": list(row.skipped_primes)})
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    ledger = cost_record(row, lo, hi, distinct_inputs=len(fixture_pairs), elapsed=elapsed,
                         peak_bytes=peak, materialized_outputs=len(candidates))
    ledger["parameters"]["measured_totals_scope"] = "11 distinct inputs, each 257 indices; L and K describe largest-bit row"
    ledger["S_peak"]["measurement_scope"] = "entire cohort including retained JSON details, candidate lists and reusable index"
    t0 = perf_counter()
    checks = {**check_local_masks(index), **check_redundancy(index), **check_recovery()}
    example = counterexample(index)
    public_row = prepare(47897, 1, 8, 15, 2, index)
    public_candidates = list(public_row.candidates(0, 20))
    public_hits = [(c.index, c.u, public_row.recover(c.u)) for c in public_candidates
                   if public_row.recover(c.u) is not None]
    assert public_row.tau == 2 and (9, 2027, (211, 227)) in public_hits
    public_fixture = {"N": 47897, "a": 1, "b": 8, "m": 15, "sigma": 2,
                      "i_start": 0, "i_stop": 20, "tau": public_row.tau,
                      "surviving_candidates": [{"index": c.index, "u": c.u} for c in public_candidates],
                      "recovered": public_hits,
                      "scope": "One declared public row/window; not a complete search strategy."}
    checks["verification_wall_seconds"] = perf_counter() - t0
    return {"status": "all assertions passed", "hardware": hardware(),
            "scope": "Known-factor witness replay and exhaustive finite local checks; no unknown RSA input factored.",
            "fixture_primality": {"method": "Lucas-Lehmer with trial-prime exponents",
                                  "exponents": exponents, "seconds": fixture_seconds},
            "cost": ledger, "checks": checks, "universal_mask_counterexample": example,
            "public_fixture": public_fixture,
            "cohort": details,
            "totals": {"distinct_inputs": len(details),
                       "indices_scanned": sum(r["indices_scanned"] for r in details),
                       "survivors": sum(r["survivors"] for r in details),
                       "successful_exact_recoveries": sum(r["successful_exact_recoveries"] for r in details)},
            "reproduce": "python problems/rsa/code/atlas-maps/check_hh_sieve.py"}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).resolve().parents[2] / 'artifacts' / 'hh-sieve' / 'verification.json')
    args = parser.parse_args()
    result = run()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    result["storage"] = {"source_bytes": sum((Path(__file__).parent / name).stat().st_size
                                                for name in ('hh_sieve.py', 'check_hh_sieve.py'))}
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({"output": str(args.output), "status": result["status"],
                      "totals": result["totals"], "checks": result["checks"],
                      "cost": result["cost"]}, indent=2))
