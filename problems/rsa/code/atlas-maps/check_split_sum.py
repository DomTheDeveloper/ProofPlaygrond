"""Focused independent reporter and budget checks for the SplitCRT adapter."""

from math import gcd, isqrt, prod
import json
import platform
from random import Random
from time import perf_counter
from unittest.mock import patch

from split_sum import DEFAULT_MODULI, _engine, _shared_index, search_split_sum


def _brute_rows(n, moduli):
    # Unit parametrization is independent of the engine's odd discriminant rows.
    return [{(a+(n % m)*pow(a, -1, m)) % m
             for a in range(m) if gcd(a, m) == 1} for m in moduli]


def _check_result(result, n):
    assert result["candidates_tested"] <= result["max_candidates"]
    assert result["period_pieces_started"] <= result["max_period_pieces"]
    assert result["alpha_rows_scanned"] <= (
        result["max_period_pieces"]*result["max_half_entries"])
    assert result["range_bisects"] == 4*result["alpha_rows_scanned"]
    if result["status"] == "factored":
        q, p = result["factors"]
        assert 1 < q <= p < n and q*p == n
    assert all(result["timings"][key] >= 0 for key in result["timings"])
    assert all(key in result["costs"] for key in
               ("T_build", "T_setup", "T_online", "T_verify", "S_index", "S_peak"))


def check():
    engine = _engine()
    assert engine is _engine()
    rng = Random(20261130)
    domains = scalar_positions = 0
    for moduli in ((4,), (8, 9), (16, 9, 5), (9, 25), DEFAULT_MODULI):
        shared = engine.SharedIndex.build(moduli)
        for _ in range(12):
            n = rng.randrange(3, 20000) | 1
            while gcd(n, prod(moduli)) != 1:
                n += 2
            rows = _brute_rows(n, moduli)
            reporter = engine.SplitCRT.prepare(shared.prepare(n))
            for lo in (1, shared.period-11, 3*shared.period+7,
                       (1 << 2046)+rng.randrange(100)):
                lo = max(1, lo)
                hi = lo+173
                actual = list(reporter.candidates(lo, hi))
                expected = [s for s in range(lo, hi+1)
                            if all(s % m in row for m, row in zip(moduli, rows))]
                assert actual == expected
                domains += 1
                scalar_positions += hi-lo+1

    # Real recovery through the adapter (no factor labels are passed to it).
    recovered = []
    for n, low, high in ((10403, 200, 216), (53*61, 100, 130),
                         (1009*1201, 2190, 2230)):
        result = search_split_sum(n, low, high)
        _check_result(result, n)
        assert result["status"] == "factored"
        assert result["method"] == "exact_discriminant_split_crt"
        assert low <= result["factor_sum"] <= high
        recovered.append({"n": n, "result": result})

    # Zero budgets and a large shared-index request must avoid construction.
    _shared_index.cache_clear()
    with patch.object(engine.SharedIndex, "build", side_effect=AssertionError("index built")):
        for kwargs, reason in (({"max_candidates": 0}, "candidate_budget"),
                               ({"max_period_pieces": 0}, "period_piece_budget"),
                               ({"max_half_entries": 0}, "half_entry_budget"),
                               ({"max_modulus_sum": 0}, "setup_budget"),
                               ({"moduli": (10**30+1,)}, "setup_budget")):
            result = search_split_sum(10403, 200, 216, **kwargs)
            _check_result(result, 10403)
            assert result["status"] == "unknown" and result["reason"] == reason
            assert not result["index_built_this_call"]
            assert result["candidates_tested"] == 0
    with patch.object(engine.SplitCRT, "prepare", side_effect=AssertionError("halves built")):
        result = search_split_sum(10403, 200, 216, max_half_entries=1)
        assert result["reason"] == "half_entry_budget"
        assert not result["half_tables_built"]
        assert max(result["half_entries"]) > 1

    # A global cap applies across many periods, including an empty first piece.
    global_cap = search_split_sum(101, 1, 30, moduli=(2,),
                                 max_candidates=3, max_period_pieces=100)
    _check_result(global_cap, 101)
    assert global_cap["reason"] == "candidate_budget"
    assert global_cap["candidates_tested"] == 3
    assert global_cap["period_pieces_started"] == 4
    assert global_cap["scanned_sum_bounds"] == [1, 6]
    assert global_cap["next_sum"] == 7 and not global_cap["interval_complete"]
    empty_cap = search_split_sum(10403, 1, 10**60, moduli=(2,),
                                max_candidates=10, max_period_pieces=1)
    _check_result(empty_cap, 10403)
    assert empty_cap["reason"] == "period_piece_budget"
    assert empty_cap["candidates_tested"] == 0
    assert empty_cap["scanned_sum_bounds"] == [1, 1]

    # Complete exhaustion and completion exactly on the candidate limit.
    exhausted = search_split_sum(101, 1, 6, moduli=(2,),
                                max_candidates=3, max_period_pieces=10)
    _check_result(exhausted, 101)
    assert exhausted["reason"] == "interval_exhausted"
    assert exhausted["interval_complete"] and exhausted["next_sum"] is None
    assert exhausted["scanned_sum_bounds"] == [1, 6]
    singleton_empty = search_split_sum(101, 1, 1, moduli=(2,))
    assert singleton_empty["interval_complete"] and singleton_empty["candidates_tested"] == 0

    # Independent cheap shortcuts may succeed even with no search budget.
    for n, factors in ((22, [2, 11]), (49, [7, 7]), (77, [7, 11])):
        result = search_split_sum(n, 1, 1, max_candidates=0, max_half_entries=0,
                                  max_period_pieces=0)
        _check_result(result, n)
        assert result["factors"] == factors and not result["interval_complete"]
    assert search_split_sum(5, 1, 20)["reason"] == "nonunit_modulus"

    # Exact supplied-sum recovery at 2048 bits tests integer handling only.
    # The tight window is a test fixture, not an N-only discovery benchmark.
    q = (1 << 1023)+643
    p = (1 << 1024)-109
    while gcd(q, prod(DEFAULT_MODULI)) != 1:
        q += 2
    while gcd(p, prod(DEFAULT_MODULI)) != 1:
        p -= 2
    n = p*q
    assert n.bit_length() == 2048
    large_input_bits = n.bit_length()
    large = search_split_sum(n, p+q, p+q, max_candidates=1)
    _check_result(large, n)
    assert large["factors"] == [q, p] and large["interval_complete"]
    huge_window = search_split_sum(n, 1 << 2047, 1 << 2048,
                                  max_candidates=2, max_period_pieces=1)
    _check_result(huge_window, n)
    assert huge_window["status"] == "unknown"

    bad = [(10403, 0, 10, {}), (10403, 10, 9, {}),
           (10403, 1.0, 10, {}), (True, 1, 10, {}),
           (10403, 1, 10, {"max_candidates": -1}),
           (10403, 1, 10, {"max_half_entries": True}),
           (10403, 1, 10, {"moduli": (4, 6)})]
    for n, low, high, kwargs in bad:
        try:
            search_split_sum(n, low, high, **kwargs)
        except ValueError:
            pass
        else:
            raise AssertionError((n, low, high, kwargs))

    # Repeated identical calls reuse the shared construction.
    _shared_index.cache_clear()
    cold = search_split_sum(10403, 200, 216)
    warm = search_split_sum(10403, 200, 216)
    assert cold["index_built_this_call"] and not warm["index_built_this_call"]
    assert cold["factors"] == warm["factors"]
    return {"reporter_domains": domains, "independent_scalar_positions": scalar_positions,
            "recovered_examples": recovered, "global_candidate_cap": global_cap,
            "empty_period_cap": empty_cap, "invalid_inputs_checked": len(bad),
            "large_input_bits": large_input_bits,
            "large_test_scope": "2048-bit integer safety and exact supplied-sum recovery only",
            "all_passed": True}


if __name__ == "__main__":
    started = perf_counter()
    result = check()
    result.update(elapsed_seconds=perf_counter()-started, python=platform.python_version())
    print(json.dumps(result, indent=2))
