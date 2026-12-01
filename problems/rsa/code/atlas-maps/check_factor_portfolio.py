"""Independent proper-split, budget, saturation and public API regressions."""
import json
from math import isqrt, prod
import subprocess
import sys
from pathlib import Path

from factor_portfolio import (DEFAULT_OPTIONS, brent_rho, factor_integer,
                              fermat_prefix, lehman, pollard_pminus1,
                              verified_pair, williams_pplus1,
                              _integer_cube_root, _lucas_v)
from geniustree import bounded_sum_window, solve
from residues import candidate_sums


def verify_pair(n, pair):
    if pair is not None:
        assert len(pair) == 2 and 1 < pair[0] <= pair[1] < n and prod(pair) == n


def check():
    exact, caps = 0, 0
    for n in range(2, 1200):
        for result in (fermat_prefix(n, 4), pollard_pminus1(n, 32),
                       brent_rho(n, 64, 3), lehman(n, 8, 64),
                       williams_pplus1(n, 32)):
            verify_pair(n, result["factors"])
            if result["factors"]:
                assert any(n % d == 0 for d in range(2, isqrt(n)+1))
            exact += 1
    for n in (2, 3, 4, 9, 15, 25, 49, 85, 97, 101*103, 211*227, 1009*1013, 65537*1000003):
        for steps in (0, 1, 2, 3, 4, 7, 8, 15, 16, 63, 64):
            for restarts in (0, 1, 2, 4, 8):
                for batch in (1, 2, 8, 64):
                    out = brent_rho(n, steps, restarts, batch)
                    assert out["steps"] <= steps and out["restarts"] <= restarts
                    assert out["product_multiplications"] <= out["steps"]
                    verify_pair(n, out["factors"])
                    caps += 1
    # Both factors divide a^32-1; the first saturated prime-power step must be
    # replayed rather than interpreted as either a factor or primality evidence.
    assert pollard_pminus1(85, 32)["factors"] == (5, 17)
    assert pollard_pminus1(15, 32)["factors"] == (3, 5)
    assert pollard_pminus1(85, 32, (x for x in (2, 3)))["factors"] == (5, 17)
    assert pollard_pminus1(257*1000003, 256)["factors"] == (257, 1000003)
    assert verified_pair(35, 35) is None and verified_pair(35, 1) is None
    assert verified_pair(35, 6) is None and verified_pair(35, True) is None

    # Integer sixth-root support for Lehman's window, and the Lucas ladder and
    # its composition law that let p+1 reuse the shared prime-power plan.
    roots = 0
    for n in list(range(0, 4000)) + [10**30, (1 << 128)-1, 47897**3, 211*((1 << 90))]:
        r = _integer_cube_root(n)
        assert r**3 <= n < (r+1)**3
        roots += 1
    lucas = 0
    for seed in range(3, 20):
        a0, a1 = 2 % 1000003, seed % 1000003
        direct = [2 % 1000003, seed % 1000003]
        for _ in range(60):
            direct.append((seed*direct[-1] - direct[-2]) % 1000003)
        for k in range(0, 60):
            assert _lucas_v(seed, k, 1000003)[0] == direct[k]
            lucas += 1
        for a in range(1, 18):
            for b in range(1, 18):
                inner = _lucas_v(seed, b, 1000003)[0]
                assert _lucas_v(seed, a*b, 1000003)[0] == _lucas_v(inner, a, 1000003)[0]

    # Lehman recovers unbalanced middle-range factors that Fermat and the
    # ratio<=2 progression sieve miss, and honors both budget caps exactly.
    for n, pair in ((211*10007, (211, 10007)), (257*65537, (257, 65537)),
                    (1009*5003, (1009, 5003)), (9973*99991, (9973, 99991)),
                    (211*227, (211, 227))):
        out = lehman(n, 400, 200000)
        assert out["factors"] == pair and out["reason"] == "found"
        verify_pair(n, out["factors"])
    for mult in (0, 1, 5, 50, 400):
        for sq in (0, 1, 10, 500):
            out = lehman(223*1000003, mult, sq)
            assert out["multipliers_tried"] <= mult and out["square_tests"] <= sq
            verify_pair(223*1000003, out["factors"])
    assert lehman(2111477, 400, 0)["factors"] is None  # zero square budget finds nothing

    # Here 839+1 = 2^3*3*5*7 divides lcm(1,...,64): every required prime power
    # fits the bound. A suitable seed collapses the relevant order modulo 839
    # without simultaneous full collapse of N, giving a proper gcd. In general
    # p+1 and p-1 success regimes can overlap. Also check the finite seed budget.
    for n, pair in ((839*1000003, (839, 1000003)), (839*65537, (839, 65537))):
        out = williams_pplus1(n, 64)
        assert out["factors"] == pair
        verify_pair(n, out["factors"])
    assert williams_pplus1(839*1000003, 64)["seeds_tried"] <= 3
    assert williams_pplus1(839*1000003, 0)["factors"] is None  # empty plan

    # Each new stage runs in solve only when its budget is enabled, and reports
    # its own method. Earlier stages are switched off so the stage is exercised.
    only_lehman = dict.fromkeys(DEFAULT_OPTIONS, 0)
    only_lehman.update(lehman_multipliers=400, lehman_squares=200000)
    out = factor_integer(211*10007, options=only_lehman)
    assert out["method"] == "lehman" and out["factors"] == (211, 10007)
    assert [s["method"] for s in out["stages"]] == ["lehman"]
    only_pplus1 = dict.fromkeys(DEFAULT_OPTIONS, 0)
    only_pplus1.update(pplus1_bound=64)
    out = factor_integer(839*1000003, options=only_pplus1)
    assert out["method"] == "williams_pplus1" and out["factors"] == (839, 1000003)
    assert [s["method"] for s in out["stages"]] == ["williams_pplus1"]

    zero = dict.fromkeys(DEFAULT_OPTIONS, 0)
    for n in (1009*1013, 1019*1000003, (1 << 127)-1):
        out = factor_integer(n, options=zero)
        assert out["status"] == "unknown" and out["factors"] is None
        assert not out["stages"]
    assert factor_integer(1019**2, options=zero)["factors"] == (1019, 1019)
    assert factor_integer(2*1019, options=zero)["factors"] == (2, 1019)
    big = (1 << 1024) + 643
    out = fermat_prefix(big*(big+2), 1)
    assert out["factors"] == (big, big+2)  # integer factors, no prime claim

    # Existing diagnostic lists retain their original predicate. Complete short
    # windows are identical, while huge windows must stop even with few hits.
    windows = 0
    for n in (2, 15, 35, 91, 143, 10403, 47897):
        for low, high in ((0, 0), (0, 1000), (430, 446), (10000, 11000)):
            result = bounded_sum_window(n, low, high, max_blocks=20, max_candidates=2000)
            assert result["complete"]
            assert result["compatible_sums"] == list(candidate_sums(n, low, high))
            windows += 1
    limited = bounded_sum_window(1009*1013, 0, 10**100, max_blocks=1, max_candidates=3)
    assert not limited["complete"] and limited["blocks"] <= 1
    assert len(limited["compatible_sums"]) <= 3

    for n in (15, 91, 47897, 1000036000099, 211*((1 << 127)-1)):
        full = solve(n, sieve_index_limit=0)
        compact = solve(n, sieve_index_limit=0, include_catalog=False)
        assert full["factors"] == compact["factors"]
        assert full["factorization"]["verified"] and compact["factorization"]["verified"]
        assert "A_catalog" in full and "A_catalog" not in compact
        verify_pair(n, full["factors"])
    explicit = solve(47897, sum_window=(430, 446), sieve_index_limit=0, include_catalog=False)
    assert explicit["sum_window"]["compatible_sums"] == [438]
    assert explicit["sum_search"]["factors"] == [211, 227]
    assert explicit["factors"] == (211, 227)
    disabled = solve(91, factor_search=False, include_catalog=False)
    assert disabled["status"] == "not_run" and "factorization" not in disabled
    cli = json.loads(subprocess.check_output([
        sys.executable, str(Path(__file__).with_name("geniustree.py")),
        "47897", "--no-catalog", "--sieve-index-limit", "0"]))
    assert cli["factors"] == [211, 227] and cli["status"] == "factored"

    invalid = 0
    for function in (factor_integer, fermat_prefix, pollard_pminus1, brent_rho,
                     lehman, williams_pplus1):
        for n in (-1, 0, 1, True, 3.5):
            try:
                function(n)
            except ValueError:
                invalid += 1
            else:
                raise AssertionError((function.__name__, n))
    for bad in (-1, True, 3.5):
        for call in (lambda: lehman(15, bad, 10), lambda: lehman(15, 10, bad),
                     lambda: williams_pplus1(15, bad),
                     lambda: _integer_cube_root(bad)):
            try:
                call()
            except ValueError:
                invalid += 1
            else:
                raise AssertionError(("budget validation", bad))
    try:
        williams_pplus1(15, 32, seeds=(2,))
    except ValueError:
        invalid += 1
    else:
        raise AssertionError("p+1 must reject seed 2")
    return {"small_integer_backend_checks": exact, "rho_budget_checks": caps,
            "complete_window_comparisons": windows, "invalid_integer_inputs": invalid,
            "cube_root_checks": roots, "lucas_ladder_checks": lucas,
            "saturation_regressions": 4, "api_cli_checks": "passed"}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
