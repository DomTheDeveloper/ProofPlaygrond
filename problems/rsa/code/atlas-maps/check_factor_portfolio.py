"""Independent proper-split, budget, saturation and public API regressions."""
import json
from math import isqrt, prod
import subprocess
import sys
from pathlib import Path

from factor_portfolio import (DEFAULT_OPTIONS, brent_rho, factor_integer,
                              fermat_prefix, pollard_pminus1, verified_pair)
from geniustree import bounded_sum_window, solve
from residues import candidate_sums


def verify_pair(n, pair):
    if pair is not None:
        assert len(pair) == 2 and 1 < pair[0] <= pair[1] < n and prod(pair) == n


def check():
    exact, caps = 0, 0
    for n in range(2, 1200):
        for result in (fermat_prefix(n, 4), pollard_pminus1(n, 32),
                       brent_rho(n, 64, 3)):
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
    for function in (factor_integer, fermat_prefix, pollard_pminus1, brent_rho):
        for n in (-1, 0, 1, True, 3.5):
            try:
                function(n)
            except ValueError:
                invalid += 1
            else:
                raise AssertionError((function.__name__, n))
    return {"small_integer_backend_checks": exact, "rho_budget_checks": caps,
            "complete_window_comparisons": windows, "invalid_integer_inputs": invalid,
            "saturation_regressions": 4, "api_cli_checks": "passed"}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
