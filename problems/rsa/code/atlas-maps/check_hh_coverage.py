"""Independent finite checks for the N-only covering-row construction.

Run with the existing atlas modules importable, or pass --atlas PATH.
The generator never receives the factor oracle's answers.  Large-bit checks
test coverage arithmetic only; they do not enumerate their huge baby windows.
"""

import argparse
from dataclasses import replace
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
import platform
import sys
from time import perf_counter
import tracemalloc

from hh_coverage import (CoverageLimitError, ceil_nth_root, cost_record,
                         covering_lambda, generate_cover, lattice_row)


COUNTS = {}


def counted(name, amount=1):
    COUNTS[name] = COUNTS.get(name, 0) + amount


def prime_oracle(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_lattice(row, *, brute=False):
    """Verify the output certificate, not the reducer's sequence of updates."""
    cert = row.lattice
    u, v = cert.u, cert.v
    A, B = sum(x*x for x in u), sum(x*x for x in v)
    C = sum(x*y for x, y in zip(u, v))
    assert 0 < A <= B and 2 * abs(C) <= A
    assert abs(u[0]*v[1] - u[1]*v[0]) == cert.determinant
    assert cert.determinant == row.N * row.m * row.m0 * row.sigma0**2
    assert 3*A*A <= 4*cert.determinant**2  # exact Hermite inequality
    for vector, (a, b) in ((u, cert.u_ab), (v, cert.v_ab)):
        assert vector == (row.N*a, row.m0*(row.sigma0**2*b-row.N*a))
        assert (b-row.gamma*a) % row.m == 0
    assert cert.u_ab == (row.a, row.b)
    assert (row.a*row.N-row.b*row.sigma**2) % row.m == 0
    assert gcd(row.a, (row.b-row.gamma*row.a)//row.m) == 1
    assert gcd(row.a, row.b) == gcd(row.a, row.m)
    assert u[0] > 0 or (u[0] == 0 and u[1] > 0)
    if row.sigma0**2 < row.N:
        assert row.b != 0
    if row.m*row.m0*row.sigma0**2 < row.N:
        assert (row.a, row.b) == (0, row.m)
        counted("forced_axis_rows")
    counted("lattice_certificates")
    if not brute:
        return
    # Every vector shorter than u lies in this exact coordinate bounding box.
    # Enumerate that whole box in original (a,b) coordinates independently.
    radius = isqrt(A)
    for a in range(-(radius//row.N), radius//row.N + 1):
        d_bound = radius // row.m0
        b_lo = -((-(row.N*a-d_bound)) // (row.sigma0**2))
        b_hi = (row.N*a+d_bound) // (row.sigma0**2)
        for b in range(b_lo, b_hi+1):
            if (a or b) and (b-row.gamma*a) % row.m == 0:
                norm = (row.N*a)**2 + (row.m0*(row.sigma0**2*b-row.N*a))**2
                assert norm >= A
                counted("brute_lattice_vectors")
    counted("brute_shortest_vector_checks")


def check_witness(cover, prepared, p, q):
    """Known p,q are used only here, after the complete batch was generated."""
    assert p*q == cover.N and 1 < p and p*p < cover.N
    matching = [(j, row) for j, row in enumerate(cover.rows)
                if row.sigma0 <= p < row.next_sigma0 and (p-row.sigma) % row.m == 0]
    assert len(matching) == 1
    at, row = matching[0]
    u = row.a*q + row.b*p
    assert (u-row.tau) % row.step == 0
    i = (u-row.tau)//row.step
    assert cover.window[0] <= i < cover.window[1]
    error_num = u*row.sigma0 - (row.a*cover.N + row.b*row.sigma0**2)
    assert error_num**2 * cover.m0**3 <= 16*cover.N*cover.m*row.sigma0**2
    assert u % row.step == row.canonical_tau
    assert prepared[at].accepts(u)
    recovered = prepared[at].recover(u)
    assert recovered is not None and 1 < recovered[0] <= recovered[1] and recovered[0]*recovered[1] == cover.N
    if recovered != (p, q):
        counted("alternative_valid_factor_pairs")
    if row.a == 0:
        lo, hi = row.axis_index_window
        assert lo <= i < hi
        counted("axis_witnesses")
    counted("factor_witnesses")
    if q.bit_length() <= 32 and not prime_oracle(q):
        counted("composite_cofactor_witnesses")


def finite_checks(build_index):
    flags = build_index((3, 5, 7, 11))
    for n in range(1001):
        for k in range(1, 8):
            r = ceil_nth_root(n, k)
            assert r**k >= n and (r == 0 or (r-1)**k < n)
            counted("integer_root_checks")
    for bits in (64, 127, 256, 513):
        for n in ((1 << bits)-1, 1 << bits, (1 << bits)+1):
            for k in (2, 3, 5, 11):
                r = ceil_nth_root(n, k)
                assert (r-1)**k < n <= r**k
                counted("integer_root_checks")
    for N in range(3, 257):
        for m in (1, 2, 3, 5, 6, 15):
            if gcd(N, m) != 1:
                continue
            for m0 in (1, 2, 5, None):
                cover = generate_cover(N, m=m, m0=m0, max_rows=10000, max_intervals=10000)
                prepared = cover.prepare_rows(flags)
                lam, D = cover.lambda_, (m*cover.m0)**3
                assert (lam-1)**2*D < 16*N <= lam*lam*D
                assert cover.window == (0, 2*lam+1)
                assert cover.metadata["complete"] and not cover.metadata["known_factors_used"]
                assert len(cover.rows) == cover.metadata["unit_residue_count"]*cover.metadata["interval_count"]
                assert all(row.tau % row.step == row.canonical_tau for row in cover.rows)
                for row in cover.rows:
                    check_lattice(row, brute=N <= 32)
                    assert row.first_p >= 2
                    assert row.empty_cell == (row.first_p > row.domain_hi)
                    assert row.empty_cell or row.first_p <= row.last_p <= row.domain_hi
                # Check every eligible public integer cell, independently of
                # whether that integer is a factor of N.
                for p in range(2, isqrt(N-1)+1):
                    if gcd(p, m) != 1:
                        continue
                    matches = [row for row in cover.rows
                               if row.sigma0 <= p < row.next_sigma0 and (p-row.sigma) % m == 0]
                    assert len(matches) == 1
                    counted("integer_cell_coverage")
                    if N % p == 0:
                        check_witness(cover, prepared, p, N//p)
                counted("complete_covers")
                # This subset exercises every pruning parameter combination;
                # all unpruned covers above independently check cell metadata.
                if N <= 64 or N % 17 == 0:
                    pruned = generate_cover(N, m=m, m0=m0, skip_empty=True,
                                            max_rows=10000, max_intervals=10000)
                    assert pruned.rows == tuple(row for row in cover.rows if not row.empty_cell)
                    p_rows = pruned.prepare_rows(flags)
                    for p in range(2, isqrt(N-1)+1):
                        if N % p == 0:
                            check_witness(pruned, p_rows, p, N//p)
                    counted("pruned_covers")
    # Explicit reduction ties: equal norms retain the original first vector;
    # half-integer inner products terminate as an already reduced basis.
    for N, m, m0, sigma, s in ((5, 1, 1, 1, 5), (5, 2, 1, 1, 1),
                               (77, 3, 2, 1, 8), (101, 15, 3, 7, 9)):
        assert lattice_row(N, m, m0, sigma, s) == lattice_row(N, m, m0, sigma, s)
        counted("deterministic_reduction_replays")
    base = generate_cover(77).prepare_rows(flags)[0]
    for a, b, u in ((0, 3, 21), (0, -3, -21), (5, 0, 55), (-5, 0, -55)):
        assert replace(base, a=a, b=b).recover(u) == (7, 11)
        assert replace(base, a=a, b=b).recover(u+1) is None
        counted("signed_axis_recovery_checks")
    assert replace(base, a=0, b=0).recover(0) is None
    for N, kwargs in ((47897, {"max_rows": 0}),
                      ((1 << 1024)-1, {"max_intervals": 0}),
                      ((1 << 1024)-1, {"m0": 1 << 500, "max_intervals": 3})):
        try:
            generate_cover(N, **kwargs)
        except CoverageLimitError:
            counted("resource_limit_checks")
        else:
            raise AssertionError("a capped partial cover must not be returned")
    assert generate_cover(3, skip_empty=True).rows == ()


def large_arithmetic_checks(build_index):
    flags = build_index((3, 5, 7, 11))
    cases = [((1 << 31)-1, (1 << 61)-1, 3),
             ((1 << 61)-1, (1 << 127)-1, 3),
             ((1 << 255)-19, (1 << 257)-93, 5)]
    records = []
    for p, q, m0 in cases:
        # The fixed input corpus has a known integer factorization.  Only its
        # product is supplied to the generator; p,q are used afterwards.
        N = p*q
        start = perf_counter()
        cover = generate_cover(N, m0=m0, max_rows=10000, max_intervals=10000)
        elapsed = perf_counter()-start
        prepared = cover.prepare_rows(flags)
        for row in cover.rows:
            check_lattice(row)
        check_witness(cover, prepared, p, q)
        records.append({"N": str(N), "N_bits": N.bit_length(), "m": 1, "m0": m0,
                        "rows": len(cover.rows), "lambda": str(cover.lambda_),
                        "generation_seconds": elapsed,
                        "known_factor_oracle": [str(p), str(q)],
                        "scope": "coverage arithmetic only; no baby-window enumeration or factoring benchmark"})
    return records


def collision_checks(build_index, collide):
    records = []
    for N in range(3, 128):
        if isqrt(N)**2 == N:
            continue  # automatic caller handles all squares first
        cover = generate_cover(N, m0=12, skip_empty=True)
        rows = cover.prepare_rows(build_index((3, 5)))
        if not rows:
            assert prime_oracle(N)
            counted("empty_cover_prime_certificates")
            continue
        for beta in (2, 3, 5, 7):
            result = collide(rows, beta, *cover.window, align=False)
            if result["status"] == "factor":
                p, q = result["factor_pair"]
                assert 1 < p <= q and p*q == N
                counted("finite_collision_factors")
                break
            if result["status"] == "exhausted":
                assert result["guard"]["status"] == "certified"
                assert prime_oracle(N)
                counted("finite_exhaustive_prime_certificates")
                break
            assert result["status"] in ("small_order", "nonunit")
            counted("honest_incomplete_base_attempts")
    # Includes prime, semiprime and prime-cube inputs.  m0=40 is a declared
    # public parameter on the prime-cube input, not inferred by the generator.
    cohort = [(47897, 1, None, 2), (100160063, 1, None, 2),
              (101**3, 1, 40, 2), (1009**3, 1, None, 2),
              (1000000007, 1, None, 5)]
    start = perf_counter()
    index = build_index((3, 5, 7, 11))
    build_seconds = perf_counter()-start
    total = {name: 0.0 for name in ("generation", "adapter", "online", "verify")}
    for N, m, m0, beta in cohort:
        start = perf_counter()
        cover = generate_cover(N, m=m, m0=m0, skip_empty=True,
                               max_rows=10000, max_intervals=10000)
        generation_seconds = perf_counter()-start
        start = perf_counter()
        rows = cover.prepare_rows(index)
        adapter_seconds = perf_counter()-start
        start = perf_counter()
        result = collide(rows, beta, *cover.window, align=False)
        online_seconds = perf_counter()-start
        start = perf_counter()
        if result["status"] == "factor":
            p, q = result["factor_pair"]
            assert 1 < p <= q and p*q == N
        else:
            assert result["status"] == "exhausted" and prime_oracle(N)
        verify_seconds = perf_counter()-start
        # Peak pass is deliberately separate from all reported timing passes.
        tracemalloc.start()
        peak_cover = generate_cover(N, m=m, m0=m0, skip_empty=True,
                                    max_rows=10000, max_intervals=10000)
        peak_rows = peak_cover.prepare_rows(index)
        peak_result = collide(peak_rows, beta, *peak_cover.window, align=False)
        _, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        assert (peak_result["status"], peak_result["factor_pair"]) == (result["status"], result["factor_pair"])
        elapsed = {"build": 0.0, "generation": generation_seconds,
                   "adapter": adapter_seconds, "online": online_seconds, "verify": verify_seconds}
        for name in total:
            total[name] += elapsed[name]
        records.append({"N": N, "N_bits": N.bit_length(), "m": m, "m0": cover.m0,
                        "beta": beta, "primes": tuple(index.flags), "rows": len(rows),
                        "lambda": cover.lambda_, "metadata": cover.metadata,
                        "seconds_untraced": elapsed, "python_traced_peak_bytes": peak,
                        "result": result,
                        "cost_record": cost_record(cover, elapsed=elapsed, index=index, peak_bytes=peak),
                        "selection": "declared fixed synthetic corpus; factors not supplied to generation"})
    total["build"] = build_seconds
    Q = len(cohort)
    return {"records": records, "Q_distinct_inputs": Q,
            "seconds_untraced_totals": total,
            "amortized_seconds_per_distinct_input": sum(total.values())/Q,
            "reusable_flag_payload_bytes": index.payload_bytes,
            "scope": "exact covering plus existing collision consumer; no asymptotic or unknown-RSA speed claim"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas", default=str(Path(__file__).resolve().parent))
    parser.add_argument("--output")
    args = parser.parse_args()
    sys.path.insert(0, args.atlas)
    from hh_sieve import build_index
    from hh_collision import collide
    sources = [Path(__file__), Path(__file__).with_name("hh_coverage.py"),
               Path(args.atlas)/"hh_sieve.py", Path(args.atlas)/"hh_collision.py"]
    before_hashes = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    start = perf_counter()
    finite_checks(build_index)
    finite_seconds = perf_counter()-start
    large = large_arithmetic_checks(build_index)
    collision = collision_checks(build_index, collide)
    cpu = "unknown"
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.exists():
        cpu = next((line.split(":", 1)[1].strip() for line in cpuinfo.read_text().splitlines()
                    if line.startswith("model name")), cpu)
    after_hashes = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    assert before_hashes == after_hashes, "source changed during the verification run"
    record = {"status": "passed", "counts": COUNTS,
              "independent_finite_check_seconds": finite_seconds,
              "large_arithmetic_only": large, "complete_collision_cohort": collision,
              "environment": {"cpu": cpu, "platform": platform.platform(),
                              "python": sys.version, "machine": platform.machine()},
              "source_sha256": after_hashes,
              "reproduce": [sys.executable, str(Path(__file__).resolve()), "--atlas", str(Path(args.atlas).resolve()),
                            "--output", str(Path(args.output).resolve()) if args.output else "<stdout>"],
              "primary_source": "https://arxiv.org/pdf/2105.11105",
              "proof_locations": ["Lemma 3.1", "Proposition 3.3", "Algorithm 4.3", "Proposition 4.4"],
              "scope": "finite independent checks accompany a proof; they are not a proof by enumeration or a new complexity bound"}
    if args.output:
        Path(args.output).write_text(json.dumps(record, indent=2)+"\n")
        print(json.dumps({"status": record["status"], "counts": COUNTS, "output": args.output}))
    else:
        print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
