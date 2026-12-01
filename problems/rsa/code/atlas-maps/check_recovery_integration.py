"""Focused compatibility checks for the main-first recovery supplement.

Only small, generated controls are used. No challenge input file is read.
Run from any directory; the JSON result includes the checked source hashes.
"""
from copy import deepcopy
from dataclasses import asdict, replace
import ast
import hashlib
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys

from check_residues import profile_hash
from compare_residue_versions import PROFILE
from factor_portfolio import DEFAULT_OPTIONS
from factor_solver import SolverBudget, solve_factor
from geniustree import solve


HERE = Path(__file__).resolve().parent
SOURCES = ("geniustree.py", "check_residues.py", "compare_residue_versions.py")


def arithmetic(value):
    """Compare public arithmetic after JSON normalization, excluding telemetry."""
    if isinstance(value, dict):
        return {key: arithmetic(item) for key, item in value.items()
                if key not in ("timings", "index_built_this_call", "plan_cold",
                               "index_reachable_bytes", "retained_working_bytes")
                and not key.endswith("_seconds")}
    if isinstance(value, list):
        return [arithmetic(item) for item in value]
    return value


def check():
    findings = []

    def require(condition, finding):
        assert condition, finding
        findings.append(finding)

    def cli(*arguments):
        return json.loads(subprocess.check_output(
            [sys.executable, str(HERE / "geniustree.py"), *map(str, arguments)]))

    zero = SolverBudget(trial_limit=0, sum_positions=0, sum_candidates=0,
                        pm1_bound=0, pm1_bases=(), rho_steps=0, rho_restarts=0,
                        multiplier_count=0, multiplier_steps=0, hint_candidates=0)
    legacy_zero = dict.fromkeys(DEFAULT_OPTIONS, 0)
    common = dict(sieve_index_limit=0, minus3_blocks=0, two_square_steps=0,
                  include_catalog=False)
    prime = 1_000_003
    normal = solve(prime, **common)
    recovery = normal["factorization"]["residue_recovery"]
    require(recovery["budget"]["trial_limit"] == recovery["budget"]["pm1_bound"] ==
            recovery["budget"]["rho_steps"] == 0,
            "default supplement disables duplicate trial, p-1 and rho")
    require(recovery["budget"]["sum_positions"] == 1_048_576 and
            recovery["budget"]["multiplier_count"] == 16,
            "default supplement retains declared sum and multiplier limits")
    require(normal["factorization"]["residue_recovery_enabled_by"] == "default_supplement",
            "omitted legacy options and window enable the default supplement")
    require("residue_recovery" not in solve(prime, **common, factor_options={})["factorization"],
            "explicit empty legacy options preserve main-only budget behavior")
    require("residue_recovery" not in solve(prime, **common,
            sum_window=(2002, 2004))["factorization"],
            "explicit legacy sum window suppresses the implicit supplement")
    require("residue_recovery" in solve(prime, **common, factor_options=legacy_zero,
            recovery_budget=zero)["factorization"],
            "explicit recovery budget enables its separate zero-budget result")
    disabled = solve(prime, **common, factor_search=False, recovery_budget=zero)
    require(disabled["status"] == "not_run" and "factorization" not in disabled,
            "factor_search=False disables full-profile recovery")
    main_wins = solve(77, **common, recovery_budget=zero)
    require(main_wins["factors"] == (7, 11) and
            "residue_recovery" not in main_wins["factorization"],
            "verified main result stops before supplemental recovery")

    n = 1009*10007
    require(solve(n, factor_only=True, recovery_budget=zero) == solve_factor(n, budget=zero),
            "factor_only delegates exactly to the deterministic direct core")
    incompatible = ({"factor_options": {}}, {"factor_search": False},
                    {"sum_strategy": "split_crt", "sum_window": (1, 2)},
                    {"tooth_bounds": (2, 10000)})
    for options in incompatible:
        try:
            solve(n, factor_only=True, **options)
        except ValueError:
            findings.append("factor_only rejects incompatible " + next(iter(options)))
        else:
            raise AssertionError(options)

    selected = replace(zero, sum_positions=10000, sum_candidates=100)
    found = solve(n, **common, factor_options=legacy_zero, recovery_budget=selected)
    portfolio = found["factorization"]
    require(found["factors"] == (1009, 10007), "full profile preserves ascending proper factors")
    require(portfolio["residue_recovery"]["factors"] == [10007, 1009],
            "nested direct-core result preserves descending factors")
    require(portfolio["verified"] and not portfolio["primality_proven"],
            "factor success sets only the proper-split verification flag")
    require(portfolio["options"] == legacy_zero and portfolio["requested_options"] == legacy_zero,
            "supplement preserves requested and executed main portfolio options")
    require("residue_recovery" in found["costs"] and "costs_scope" in portfolio and
            "elapsed_seconds_scope" in portfolio,
            "supplemental costs and legacy elapsed-time scope are explicit")
    proved = solve(2, **common, factor_options=legacy_zero, recovery_budget=zero)
    require(proved["status"] == "prime" and proved["factorization"]["primality_proven"]
            and not proved["factorization"]["verified"] and proved["factors"] is None,
            "exhaustive prime proof does not pretend to be a proper split")
    hinted = solve(n, **common, factor_options=legacy_zero,
                   recovery_budget=replace(zero, hint_candidates=1),
                   rounded_hint={"value": isqrt(10007**2-1009**2)})
    require(hinted["factors"] == (1009, 10007), "explicit rounded hint reaches the recovery core")

    require(cli(n, "--factor-only", "--recovery-budget", json.dumps(asdict(zero))) ==
            solve_factor(n, budget=zero), "direct-core CLI and API results are identical")
    flags = ("--no-catalog", "--sieve-index-limit", 0,
             "--minus3-blocks", 0, "--two-square-steps", 0)
    plain = cli(prime, *flags)
    require("residue_recovery" in plain["factorization"],
            "plain CLI preserves omitted factor_options as None")
    explicit = cli(prime, *flags, "--factor-rho-steps", 0)
    require("residue_recovery" not in explicit["factorization"],
            "explicit CLI factor option suppresses the implicit supplement")
    require(cli(n, "--factor-only", "--recovery-seconds", 0)["reason"] == "deadline",
            "direct-core CLI cooperative deadline reaches the core")
    require(arithmetic(plain) == arithmetic(json.loads(json.dumps(normal))),
            "full-profile CLI and API arithmetic agree after telemetry removal")

    ast.parse(PROFILE)
    findings.append("embedded historical-profile comparison program parses")
    for number in (77, prime):
        enabled = solve(number, **common)
        disabled = solve(number, **common, factor_search=False)
        require(profile_hash(deepcopy(enabled)) == profile_hash(deepcopy(disabled)),
                f"historical profile hash excludes recovery additions at N={number}")
    return {
        "status": "passed", "checks": len(findings), "findings": findings,
        "inputs": [2, 77, prime, n],
        "scope": "small generated controls only; no repository challenge searches",
        "source_sha256": {name: hashlib.sha256((HERE/name).read_bytes()).hexdigest()
                          for name in SOURCES},
    }


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
