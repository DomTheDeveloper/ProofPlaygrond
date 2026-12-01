"""Independent bounded-search checks; no factor labels enter the search API."""

from math import isqrt
from time import perf_counter
import json

from missing_sum import default_missing_sum_index, search_missing_sum
from power_fiber_search import HalfSumIndex


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def expected_splits(n, low, high):
    return [(q, n//q) for q in range(2, isqrt(n)+1)
            if n % q == 0 and low <= q+n//q <= high]


def valid_split(n, result):
    pair = result["factors"]
    return pair is None or 1 < pair[0] <= pair[1] < n and pair[0]*pair[1] == n


def small_complete_checks():
    """Independent divisor enumeration, including odd nonsquare non-semiprimes."""
    shared = default_missing_sum_index()
    cases = splits = 0
    for n in range(3, 701, 2):
        if isqrt(n)**2 == n:
            continue
        windows = ((0, n+2), (0, 0), (isqrt(4*n), isqrt(4*n)+19),
                   (n//4, n//3+11))
        for low, high in windows:
            result = search_missing_sum(n, sum_bounds=(low, high), shared=shared,
                                        max_blocks=16, max_candidates=10000,
                                        collect_candidates=True, stop_on_factor=False)
            expected = expected_splits(n, low, high)
            require(valid_split(n, result), ("invalid split", n, low, high))
            require(bool(expected) == (result["status"] == "factored"),
                    ("complete recovery", n, low, high, result, expected))
            require(result["interval_complete"], ("incomplete small interval", n, result))
            require(result["compatible_sums"] == sorted(set(result["compatible_sums"])),
                    ("ordered candidates", n, result))
            require(all(q+p in result["compatible_sums"] for q, p in expected),
                    ("lost factor sum", n, low, high, result, expected))
            cases += 1
            splits += bool(expected)
    return {"complete_integer_interval_cases": cases, "cases_with_proper_split": splits}


def local_screen_checks():
    """Check emitted masks against literal prime-square and unit-product rows."""
    primes = (3, 5, 7)
    shared = HalfSumIndex(primes, lift="sparse", dyadic=True, width=13)
    qr = {p: {x*x % (p*p) for x in range(p*p)} for p in primes}
    cases = 0
    for n in range(101, 351, 2):
        if isqrt(n)**2 == n:
            continue
        for low, high in ((0, n+1), (39, 65), (60, 120)):
            out = search_missing_sum(n, sum_bounds=(low, high), shared=shared,
                                     max_blocks=100, max_candidates=10000,
                                     stop_on_factor=False, collect_candidates=True)
            a0, a1 = out["effective_sum_bounds"]
            # Independent unit enumeration for the exact mod-32 sum row.
            unit_sums = {(u+n*pow(u, -1, 32)) % 32 for u in range(1, 32, 2)}
            expected = [s for s in range(a0, a1+1, 2)
                        if s % 32 in unit_sums
                        and all(((s//2)**2-n) % (p*p) in qr[p] for p in primes)]
            require(out["compatible_sums"] == expected,
                    ("literal local rows", n, low, high, out, expected))
            require(out["candidates_tested"] == len(expected), ("counter", out))
            cases += 1
    return {"literal_local_interval_cases": cases}


def boundary_checks():
    cases = 0
    # Candidate limits count all emitted survivors, and block limits count
    # every screened block, including blocks with no survivors.
    shared = HalfSumIndex((), lift="prime", dyadic=False, width=5)
    for blocks in (0, 1, 2, 5):
        for candidates in (0, 1, 3, 7):
            out = search_missing_sum(1009, sum_bounds=(64, 130), shared=shared,
                                     max_blocks=blocks, max_candidates=candidates,
                                     collect_candidates=True)
            require(out["blocks"] <= blocks and out["candidates_tested"] <= candidates,
                    ("budget exceeded", blocks, candidates, out))
            require(out["half_sum_positions_screened"] <= 5*blocks,
                    ("traversal not bounded", out))
            require(out["candidates_tested"] == out["square_tests"] == len(out["compatible_sums"]),
                    ("candidate counters", out))
            require(out["factors"] is None, ("prime falsely factored", out))
            require(not out["interval_complete"], ("budget claimed completeness", out))
            if blocks == 0 or candidates == 0:
                require(out["blocks"] == 0 and out["index_reachable_bytes"] == 0,
                        ("zero budget built index", out))
            cases += 1
    # Endpoints are inclusive, including exactly one admissible even sum.
    for low, high, found in ((203, 204, True), (204, 204, True),
                             (204, 205, True), (205, 205, False),
                             (200, 203, False), (205, 210, False)):
        out = search_missing_sum(10403, sum_bounds=(low, high))
        require((out["status"] == "factored") == found,
                ("inclusive endpoints", low, high, out))
        require(valid_split(10403, out), ("endpoint split", out))
        cases += 1
    for n, factors, method in ((2, None, None), (4, [2, 2], "even_division"),
                               (12, [2, 6], "even_division"),
                               (49, [7, 7], "perfect_square")):
        out = search_missing_sum(n, sum_bounds=(0, 0), max_blocks=0, max_candidates=0)
        require(out["factors"] == factors, ("shortcut", n, out))
        if method is not None:
            require(out["method"] == method, ("shortcut method", n, out))
        cases += 1
    # A factor found at the first tested sum does not imply all sums were listed.
    out = search_missing_sum(10403, sum_bounds=(204, 1000), collect_candidates=True)
    require(out["status"] == "factored" and not out["interval_complete"],
            ("factor early-stop scope", out))
    cases += 1
    # Keep the first split when a general composite has several in the interval.
    out = search_missing_sum(105, stop_on_factor=False, collect_candidates=True)
    require(out["factors"] == [7, 15] and out["interval_complete"],
            ("first arbitrary-composite split", out))
    cases += 1
    invalid = [dict(n=0), dict(n=-15), dict(n=True), dict(n=15.0),
               dict(n=15, max_blocks=-1), dict(n=15, max_candidates=None),
               dict(n=15, sum_bounds=(-1, 5)), dict(n=15, sum_bounds=(5, 4)),
               dict(n=15, sum_bounds=(4, 4.0)), dict(n=15, shared=object())]
    for args in invalid:
        try:
            search_missing_sum(**args)
        except ValueError:
            cases += 1
        else:
            raise AssertionError(("invalid input accepted", args))
    return {"boundary_budget_shortcut_validation_cases": cases}


def large_integer_checks():
    cases = []
    for factor_bits in (65, 128, 256, 512, 1024):
        # Odd integers are intentional: the API certifies a proper split,
        # and does not promise primality. Their product is far beyond int64.
        q = (1 << factor_bits)+13
        p = q+42
        n = p*q
        out = search_missing_sum(n, max_blocks=1, max_candidates=1)
        require(out["factors"] == [q, p], ("arbitrary-precision close pair", factor_bits, out))
        require(out["square_tests"] == 1 and out["blocks"] == 1,
                ("large close pair counters", out))
        cases.append({"N_bits": n.bit_length(), "square_tests": out["square_tests"],
                      "blocks": out["blocks"], "seconds": out["timings"]["total_seconds"]})
    # A supplied exact interval also needs no native-width conversion.
    p = (1 << 256)+101
    q = (1 << 255)+13
    out = search_missing_sum(p*q, sum_bounds=(p+q, p+q), max_blocks=1, max_candidates=1)
    require(out["factors"] == [q, p], ("large exact interval", out))
    return {"large_close_integer_pairs": cases, "large_singleton_interval_cases": 1,
            "scope": "Integer-factor correctness controls, not blind random RSA success rates"}


if __name__ == "__main__":
    started = perf_counter()
    result = {}
    for check in (small_complete_checks, local_screen_checks, boundary_checks, large_integer_checks):
        result.update(check())
    result["elapsed_seconds"] = perf_counter()-started
    print(json.dumps(result, indent=2))
