"""Independent oracles and controlled measurements for hh_batch.py.

The complete-class cohort uses public coefficient construction. Equal-mask
controls deliberately use known factors to construct cancellation identities.
No cohort is a full unknown-RSA factoring benchmark. Measurements include
tracemalloc overhead and expose every expanded row-candidate incidence.
"""

import argparse
import json
from math import gcd
from pathlib import Path
import platform
import os
import sys
from time import perf_counter
import tracemalloc

from hh_batch import build_batch_index, cost_record, normalized_masks, prepare_batch
from hh_sieve import prepare


def crt_pair(a, m, b, n):
    return (a + m * ((b - a) * pow(m, -1, n) % n)) % (m * n)


def local_pairs(row, ell):
    return {(row.a * y + row.b * x) % ell
            for x in range(ell) for y in range(ell) if x * y % ell == row.N % ell}


def oracle_indices(row, start, stop, primes):
    allowed = [(ell, local_pairs(row, ell)) for ell in primes]
    return tuple(i for i in range(start, stop)
                 if all((row.tau + row.step * i) % ell in mask for ell, mask in allowed))


def ll_test(exponent):
    n, s = (1 << exponent) - 1, 4
    for _ in range(exponent - 2):
        s = (s * s - 2) % n
    return s == 0


def fixture_specs():
    # (a,b) changes by (D*p,-D*q), preserving a*q+b*p and local masks.
    p, q, D = 7, 11, 15
    same = [(77, 1 + k * D * p, 1 - k * D * q, 1, 0) for k in range(32)]
    yield "engineered_same_signature", same, 0, 256, (p, q), {
        "selection": "Known factors construct distinct signed weights with identical masks and identical true sum.",
        "formula": "a=1+15*k*p, b=1-15*k*q, m=1, 0<=k<32"}
    N, m, L = 47897, 7, 15
    complete = []
    for t in range(L):
        for c in range(1, L):
            if gcd(c, L) != 1:
                continue
            tau = m * m * t % L
            b0 = tau * pow(2, -1, m) % m
            a0 = (tau - b0) * pow(N, -1, m * m) % (m * m)
            a = crt_pair(a0, m * m, 1, L)
            b = crt_pair(b0, m * m, c * pow(m, 4, L) * pow(4 * N, -1, L) % L, L)
            complete.append((N, a or m * m * L, b or m * m * L, m, 1))
    yield "complete_generic_classes", complete, 0, 7680, (211, 227), {
        "selection": "Rows use N and public CRT formulas only; the window [0,7680) is declared. Factors verify retained witnesses.",
        "formula": "All t mod15 and c in units mod15; a,b positive representatives modulo735.",
        "expected_raw_groups": 120, "expected_aligned_groups": 8}
    mixed = []
    for k, a in enumerate(range(-16, 17)):
        if not a:
            continue
        b = a + 2 * (k + 1)
        mixed.append((77, a, b or 2, 2, 1))
    yield "mixed_degenerate_stationary", mixed, -512, 513, (7, 11), {
        "selection": "Signed public coefficients, including divisibility by3 or5; fixed common window.",
        "formula": "a=-16..16 except0, b=a+2*(enumeration_index+1), m=2"}
    p, q = (1 << 127) - 1, (1 << 521) - 1
    large = [(p * q, 1 + k * 15 * p, 1 - k * 15 * q, 1, 0) for k in range(24)]
    yield "large_known_witness_control", large, p + q - 128, p + q + 129, (p, q), {
        "selection": "Known Mersenne factors select the common short witness window and cancelling signed coefficients.",
        "formula": "p=2^127-1, q=2^521-1; a=1+15*k*p, b=1-15*k*q, m=1"}


def verify_local_normalization(index):
    checks = 0
    for N in (15, 49, 77, 143):
        for a in (-5, -3, -1, 1, 3, 5):
            for b in (-5, -3, -1, 1, 3, 5):
                row = prepare(N, a, b, index=index.residue_index)
                for local in normalized_masks(row, index):
                    expected = local_pairs(row, local.prime)
                    assert local.mask == bytes(int((row.tau + row.step * i) % local.prime in expected)
                                               for i in range(local.prime))
                    checks += 1
    return checks


def extra_checks():
    # Different step sizes can share the same raw index mask.
    index = build_batch_index((3, 5, 7, 11))
    rows = (prepare(77, 1, 1, 1, 0, index.residue_index),
            prepare(77, 1, 31, 2, 1, index.residue_index))
    result = prepare_batch(rows, 0, 96, index=index).scan()
    assert len(result.plan.groups) == 1
    assert rows[0].step != rows[1].step
    assert 18 in tuple(result.row_indices(0)) and 57 in tuple(result.row_indices(1))
    # Large CRT phases do not authorize scanning the gaps between row windows.
    wide_index = build_batch_index((3, 5, 7, 11, 13, 17, 19, 23, 29, 31))
    # Same centered masks, but different very large CRT phases within ONE group.
    # Keep a=b=1 modulo every fresh prime and prescribe tau modulo49.
    fresh_product = wide_index.modulus // 7
    wide_rows = []
    for tau in (0, 1, 2):
        b0 = tau * pow(2, -1, 7) % 7
        a0 = (tau - b0) * pow(47897, -1, 49) % 49
        a = crt_pair(a0, 49, 1, fresh_product)
        b = crt_pair(b0, 49, 1, fresh_product)
        wide_rows.append(prepare(47897, a, b, 7, 1, wide_index.residue_index))
    wide_rows = tuple(wide_rows)
    wide_plan = prepare_batch(wide_rows, -4, 5, index=wide_index, strategy="aligned")
    wide_result = wide_plan.scan()
    assert len(wide_plan.groups) == 1
    assert wide_result.statistics()["union_scan_positions"] <= 27
    assert wide_result.statistics()["envelope_scan_positions"] > 10**9
    for row_id, row in enumerate(wide_rows):
        assert tuple(wide_result.row_indices(row_id)) == oracle_indices(row, -4, 5, wide_index.primes)
    for strategy in ("individual", "raw", "aligned"):
        empty = prepare_batch(rows, 4, 4, index=index, strategy=strategy).scan()
        assert empty.statistics()["union_scan_positions"] == 0
        assert empty.statistics()["row_candidate_incidences"] == 0
    return {"cross_step_group": result.statistics(),
            "large_CRT_union_guard": wide_result.statistics(),
            "large_CRT_modulus": wide_index.modulus}


def run():
    t0 = perf_counter()
    assert ll_test(127) and ll_test(521)
    fixture_primality_seconds = perf_counter() - t0
    extra = extra_checks()
    tracemalloc.start()
    t0 = perf_counter()
    index = build_batch_index((3, 5))
    build_seconds = perf_counter() - t0
    normalization_checks = verify_local_normalization(index)
    reports = []
    distinct_N = set()
    for name, specs, start, stop, (p, q), selection in fixture_specs():
        t0 = perf_counter()
        rows = tuple(prepare(*spec, index=index.residue_index) for spec in specs)
        row_setup = perf_counter() - t0
        distinct_N.update(row.N for row in rows)
        # This independent oracle is intentionally outside algorithm timings.
        t0 = perf_counter()
        expected = tuple(oracle_indices(row, start, stop, index.primes) for row in rows)
        oracle_seconds = perf_counter() - t0
        witnesses = {}
        for r, row in enumerate(rows):
            u = row.a * q + row.b * p
            assert (u - row.tau) % row.step == 0
            i = (u - row.tau) // row.step
            if start <= i < stop:
                witnesses[r] = i
                assert i in expected[r]
        methods = {}
        for strategy in ("individual", "raw", "aligned"):
            tracemalloc.reset_peak()
            t0 = perf_counter()
            plan = prepare_batch(rows, start, stop, index=index, strategy=strategy)
            grouping_setup = perf_counter() - t0
            t0 = perf_counter()
            result = plan.scan()
            query_seconds = perf_counter() - t0
            for r in range(len(rows)):
                assert tuple(result.row_indices(r)) == expected[r]
            t0 = perf_counter()
            recovered, witness_hits = 0, set()
            for r, candidate, factors in result.recover():
                if factors is not None:
                    assert factors[0] > 1 and factors[0] * factors[1] == rows[r].N
                    recovered += 1
                    if candidate.index == witnesses.get(r):
                        assert factors == tuple(sorted((p, q)))
                        witness_hits.add(r)
            verification_seconds = perf_counter() - t0
            assert len(witness_hits) == len(witnesses)
            _, peak = tracemalloc.get_traced_memory()
            elapsed = {"build": build_seconds, "setup": row_setup + grouping_setup,
                       "query": query_seconds, "verify": verification_seconds}
            methods[strategy] = {
                "statistics": result.statistics(), "cost": cost_record(plan, result, elapsed=elapsed, peak_bytes=peak),
                "row_setup_seconds_shared": row_setup, "normalization_group_setup_seconds": grouping_setup,
                "recoveries": recovered, "true_witness_rows_retained": len(witness_hits),
                "timing_scope": "one measured pass under tracemalloc; input rows reused between strategies",
                "peak_scope": "Python traced live allocations include independent oracle and earlier report metadata; excludes native/RSS",
            }
            del result, plan
        if name == "complete_generic_classes":
            assert methods["raw"]["statistics"]["groups"] == 120
            assert methods["aligned"]["statistics"]["groups"] == 8
        incidences = {methods[s]["statistics"]["row_candidate_incidences"] for s in methods}
        assert len(incidences) == 1
        reports.append({"name": name, "selection": selection, "N_bits": rows[0].N.bit_length(),
                        "row_count": len(rows), "i_start": str(start), "i_stop": str(stop),
                        "independent_oracle_seconds": oracle_seconds,
                        "witness_rows_in_declared_window": len(witnesses), "methods": methods})
        del rows, expected
    tracemalloc.stop()
    cpu_file = Path('/proc/cpuinfo')
    cpu = next((line.split(':', 1)[1].strip() for line in cpu_file.read_text().splitlines()
                if line.startswith('model name')), None) if cpu_file.exists() else None
    return {
        "status": "all assertions passed", "scope": "finite shared-predicate prototype; no HH collision implementation or exponent claim",
        "hardware": {"cpu": cpu, "logical_cpus": os.cpu_count(), "platform": platform.platform(),
                     "python": sys.version, "clock": "perf_counter wall seconds", "tracemalloc_enabled_for_benchmarks": True},
        "shared_index": {"primes": index.primes, "CRT_modulus": index.modulus,
                         "square_flag_payload_bytes": index.residue_index.payload_bytes,
                         "build_seconds": build_seconds, "Q_distinct_benchmark_inputs": len(distinct_N),
                         "build_seconds_per_distinct_input": build_seconds / len(distinct_N)},
        "fixture_primality_seconds": fixture_primality_seconds,
        "normalization_pair_oracle_checks": normalization_checks,
        "extra_checks": extra, "cohorts": reports,
        "reproduce": "python problems/rsa/code/atlas-maps/check_hh_batch.py",
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run()
    result["source_bytes"] = sum((Path(__file__).parent / name).stat().st_size
                                   for name in ('hh_batch.py', 'check_hh_batch.py'))
    encoded = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(encoded)
    else:
        print(encoded, end='')
