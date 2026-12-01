"""Deterministic, bounded recovery of a verified proper factor pair.

``solve_factor(N)`` uses public N alone.  Optional sum intervals, cursors, known
divisor candidates, and rounded hints are explicit inputs; no fixture labels or
factor tables are consulted.  A miss means ``unknown``, never a hardness claim.
The returned pair is a proper split, not a claim that both entries are prime.

The sum budget counts *raw integer positions*.  Its cursor describes this call's
contiguous checked prefix: modularly rejected positions and exactly checked
survivors.  One modular lookahead after the candidate cap distinguishes a fully
exhausted window from an untested final survivor.  A supplied interval restricts
the claimed coverage; completing it does not certify global failure.

Without ``deadline`` or ``measure=True``, results, counters, and stage records
depend only on the arguments, including when process caches are warm.  Timings
are opt-in.  Deadlines use absolute ``time.perf_counter()`` seconds and are
cooperative; a single Python big-integer operation is not interruptible.

Counters count the named operations, not CPU instructions or hidden operations
inside Python's bigint algorithms.  Stage counts include central verification
work.  Helper preprocessing metadata describes logical cold preparation and is
independent of actual cache warmth.  Actual residue cache measurements occur
only in the optional measurements object.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import asdict, dataclass, fields
from functools import lru_cache
import hashlib
import importlib.util
from math import gcd, isfinite, isqrt, prod
from pathlib import Path
import sys
from time import perf_counter, perf_counter_ns


DECLARED_COMPONENTS = ((2, 10), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1))
INDEX_CACHE_LIMIT = 16

COSTS = {
    "model": (
        "Python arbitrary-precision integers; finite declared work budgets. "
        "Let b be the maximum bit length of relevant inputs and intermediates "
        "(including interval endpoints, multipliers, discriminants, and hint "
        "powers), m_i the effective residue moduli, A,B the CRT half sizes, "
        "J the number of period pieces intersected by the capped window, and "
        "K the emitted survivors including any one lookahead. Conservative "
        "bit bounds use classical multiplication/division; integer square roots "
        "are allowed O(b^2 log(b+2)). Reading caller inputs costs at least their "
        "total encoding length. Integer-entry space bounds carry O(b) bits per "
        "entry; Python object overhead is not treated as free."
    ),
    "T_build": (
        "Shared residue square flags and binary unit inverses for effective "
        "moduli m_i: O(sum(m_i)) iterations plus gcd/inverse costs, conservatively "
        "O(sum(m_i)*b^2 log(b+2)) bits; at most 16 "
        "selected indices cached. Conventional schedule construction is included "
        "in its inclusive stage timing and exposed as logical preprocessing."
    ),
    "T_setup": (
        "Per N: six base-prime gcds, adaptive local rows, and two CRT half lists "
        "of sizes A,B; O(sum(m_i)+(A+B) log(A+B+2)) integer work, conservatively "
        "multiplied by b^2 log(b+2) for bit cost. Optional hint endpoint decoding "
        "is charged to its stage: degree k and coefficient/estimate/error bit "
        "lengths are explicit inputs, and b includes their powered intermediates. "
        "Exponentiation and integer k-th-root costs depend on k; the hint setup "
        "is not advertised as constant time or polynomial in log N alone."
    ),
    "T_online": (
        "At most trial_limit/2 odd trial divisions, conservatively "
        "O(trial_limit*b^2) bit work; a raw sum window of at most "
        "sum_positions positions, at most sum_candidates exact survivor tests "
        "and one modular lookahead. Split CRT pays O(J*A*log(B+2) + "
        "K*log(A+2)) comparisons/arithmetic, plus endpoint divisions; a "
        "conservative bit bound multiplies this by b^2. Multiplied Fermat "
        "tests at most multiplier_count*multiplier_steps squares, with "
        "O(multiplier_count*multiplier_steps*b^2 log(b+2)) conservative bit "
        "cost plus its explicitly charged residue/schedule preparation. "
        "P-1 costs O(len(pm1_bases)*pm1_bound*b^2) modular bit work plus "
        "schedule construction and bounded checkpoint replay. Brent costs "
        "O(rho_steps*b^2) modular/gcd bit work over all rho_restarts, plus "
        "restart setup. Helper setup caps and exact named counters are returned."
    ),
    "T_verify": (
        "Every accepted split passes 1<d<N, exact division, and product equality; "
        "each tested sum additionally uses an exact discriminant square root "
        "and parity check, conservatively O(b^2 log(b+2)) per candidate. "
        "Hints test at most hint_candidates divisors with O(hint_candidates*b^2) "
        "division cost, in addition to their degree-dependent endpoint setup."
    ),
    "S_index": (
        "At most 16 shared residue indices, each O(sum(m_i)) entries; per-N "
        "local rows and A+B CRT half entries. Conventional caches are bounded "
        "by their helper's declared preprocessing limits."
    ),
    "S_peak": (
        "Shared indices plus O(sum(m_i)+A+B) local/CRT entries and an O(A) "
        "reporting heap, without materializing the full sum window; helper "
        "sieve/schedule storage is charged separately in preprocessing."
    ),
}


def _integer(value, name, minimum=None):
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be an integer (not bool)")
    if minimum is not None and value < minimum:
        raise ValueError(f"{name} must be >= {minimum}")
    return value


@dataclass(frozen=True)
class SolverBudget:
    trial_limit: int = 10_000
    sum_positions: int = 1_048_576
    sum_candidates: int = 100_000
    pm1_bound: int = 10_000
    pm1_bases: tuple[int, ...] = (2, 3)
    rho_steps: int = 65_536
    rho_restarts: int = 4
    multiplier_count: int = 16
    multiplier_steps: int = 256
    hint_candidates: int = 10_000

    def __post_init__(self):
        for item in fields(self):
            if item.name != "pm1_bases":
                _integer(getattr(self, item.name), item.name, 0)
        if not isinstance(self.pm1_bases, (tuple, list)):
            raise TypeError("pm1_bases must be a finite tuple or list of integers")
        bases = tuple(_integer(base, "pm1 base", 2) for base in self.pm1_bases)
        object.__setattr__(self, "pm1_bases", bases)


def _budget(value):
    if value is None:
        return SolverBudget()
    if isinstance(value, SolverBudget):
        return value
    if isinstance(value, Mapping):
        return SolverBudget(**dict(value))
    raise TypeError("budget must be SolverBudget, a field mapping, or None")


def _hint(value, n):
    if value is None:
        return None
    if not isinstance(value, Mapping):
        raise TypeError("hint must be a mapping or None")
    allowed = {"value", "estimate", "error", "alpha", "beta", "degree", "odd_only"}
    if set(value) - allowed:
        raise ValueError("unknown hint fields: " + repr(sorted(set(value) - allowed)))
    if "value" not in value and "estimate" not in value:
        raise ValueError("hint requires value (or its estimate alias)")
    estimate = _integer(value.get("value", value.get("estimate")), "hint.value")
    if "estimate" in value:
        alias = _integer(value["estimate"], "hint.estimate")
        if alias != estimate:
            raise ValueError("hint value and estimate disagree")
    normalized = {
        "value": estimate,
        "error": _integer(value.get("error", 0), "hint.error", 0),
        "alpha": _integer(value.get("alpha", 1), "hint.alpha", 1),
        "beta": _integer(value.get("beta", -1), "hint.beta"),
        "degree": _integer(value.get("degree", 2), "hint.degree", 1),
        "odd_only": value.get("odd_only", False),
    }
    alpha, beta = normalized["alpha"], normalized["beta"]
    if beta >= 0 and alpha <= beta:
        raise ValueError("positive hint family requires alpha > beta >= 0")
    if beta < 0 and alpha < -beta:
        raise ValueError("negative hint family requires alpha >= abs(beta)")
    if not isinstance(normalized["odd_only"], bool):
        raise TypeError("hint.odd_only must be bool")
    if normalized["odd_only"] and n % 2 == 0:
        raise ValueError("odd-only hint recovery requires odd N")
    return normalized


@lru_cache(maxsize=4)
def _load_module(filename):
    """Load sibling code without polluting generic names such as ``engine``."""
    path = Path(filename).resolve()
    name = "_rsa_bounded_" + path.stem + "_" + hashlib.sha256(
        str(path).encode("utf-8")).hexdigest()[:16]
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    try:
        spec.loader.exec_module(module)
    except BaseException:
        sys.modules.pop(name, None)
        raise
    return module


def _residue_module():
    return _load_module(str(Path(__file__).resolve().parent.parent /
                            "residue-lifts" / "engine.py"))


@lru_cache(maxsize=INDEX_CACHE_LIMIT)
def _shared_index(moduli):
    return _residue_module().SharedIndex.build(moduli)


def _effective_moduli(n):
    """Remove only proved redundant prime-power lifts, preserving all integers."""
    result = []
    for prime, exponent in DECLARED_COMPONENTS:
        if prime == 2:
            if n % 8 in (3, 7):
                exponent = min(exponent, 3)
            elif n % 8 == 5:
                exponent = min(exponent, 5)
        elif exponent > 1 and pow(n % prime, (prime - 1) // 2, prime) == prime - 1:
            exponent = 1
        result.append(prime**exponent)
    return tuple(result)


def solve_factor(n, *, budget=None, sum_interval=None, next_sum=None, hint=None,
                 known_divisors=(), deadline=None, measure=False):
    """Return a JSON-compatible verified split, proven prime, or bounded miss.

    ``sum_interval=(L,U)`` is inclusive and intersected with necessary bounds
    for a proper factor sum. ``next_sum`` is an arbitrary nonnegative integer
    cursor, clipped upward to that interval. All optional hints are caller
    supplied; ``value`` estimates floor((alpha*p**degree+beta*q**degree)**(1/k))
    within integer ``error``, for p>q and k=degree. ``estimate`` aliases value.

    Integer budgets and inputs reject bool. Invalid/trivial *integer* known
    divisor candidates are ignored after verification. All argument and hint
    validation precedes any successful factor return.
    """
    if not isinstance(measure, bool):
        raise TypeError("measure must be bool")
    started = perf_counter_ns() if measure else 0
    n = _integer(n, "n", 2)
    budget = _budget(budget)
    hint = _hint(hint, n)
    if sum_interval is not None:
        if not isinstance(sum_interval, (tuple, list)) or len(sum_interval) != 2:
            raise TypeError("sum_interval must be a two-element tuple or list")
        low = _integer(sum_interval[0], "sum_interval lower endpoint", 0)
        high = _integer(sum_interval[1], "sum_interval upper endpoint", 0)
        if high < low:
            raise ValueError("sum_interval must have lower <= upper")
        sum_interval = (low, high)
    if next_sum is not None:
        next_sum = _integer(next_sum, "next_sum", 0)
    if isinstance(known_divisors, (str, bytes, Mapping)):
        raise TypeError("known_divisors must be a finite iterable of integers")
    try:
        known_divisors = tuple(known_divisors)
    except TypeError as error:
        raise TypeError("known_divisors must be a finite iterable of integers") from error
    for candidate in known_divisors:
        _integer(candidate, "known divisor")
    if deadline is not None:
        if isinstance(deadline, bool) or not isinstance(deadline, (int, float)):
            raise TypeError("deadline must be a finite absolute perf_counter value")
        try:
            deadline = float(deadline)
        except OverflowError as error:
            raise ValueError("deadline must be finite") from error
        if not isfinite(deadline):
            raise ValueError("deadline must be finite")

    counts = dict.fromkeys((
        "trial_divisions", "known_divisors_checked", "base_prime_gcds",
        "square_tests", "integer_square_roots", "sum_candidates_generated",
        "sum_candidates_tested", "hint_candidates_tested", "factor_verifications",
        "factor_divisions", "factor_products", "even_remainder_tests",
    ), 0)
    stages, stage_times = [], []
    verification_ns = 0
    residue_measurements = None
    root = isqrt(n)
    lower_root = isqrt(4*n)
    counts["integer_square_roots"] += 2
    safe_low = lower_root + (lower_root*lower_root < 4*n)
    safe_high = n//2 + 2 if n % 2 == 0 else n//3 + 3
    domain_low, domain_high = safe_low, safe_high
    if sum_interval is not None:
        domain_low = max(domain_low, sum_interval[0])
        domain_high = min(domain_high, sum_interval[1])
    start = max(domain_low, next_sum) if next_sum is not None else domain_low
    has_remaining = start <= domain_high
    end = min(domain_high, start + budget.sum_positions - 1) if (
        has_remaining and budget.sum_positions) else None
    coverage = {
        "scope": "this call within the declared remaining sum interval",
        "valid_sum_bounds": [safe_low, safe_high],
        "requested_sum_interval": list(sum_interval) if sum_interval is not None else None,
        "search_sum_interval": [domain_low, domain_high] if domain_low <= domain_high else None,
        "start_sum": start,
        "window_end": end,
        "checked_through": start-1,
        "positions_covered": 0,
        "window_complete": not has_remaining,
        "interval_complete": not has_remaining,
        "next_sum": start if has_remaining else None,
    }

    def expired():
        return deadline is not None and perf_counter() >= deadline

    def begin():
        return dict(counts), perf_counter_ns() if measure else 0

    def record(name, before, status, reason, parameters=None, witness=None,
               extra=None):
        snapshot, tick = before
        row = {"stage": name, "status": status, "reason": reason,
               "counts": {key: value-snapshot.get(key, 0)
                          for key, value in counts.items()
                          if value != snapshot.get(key, 0)},
               "parameters": parameters or {}, "witness": witness}
        if extra:
            row.update(extra)
        stages.append(row)
        if measure:
            stage_times.append({"stage": name, "inclusive_ns": perf_counter_ns()-tick})

    def verify(candidate):
        nonlocal verification_ns
        tick = perf_counter_ns() if measure else 0
        counts["factor_verifications"] += 1
        pair = None
        if isinstance(candidate, int) and not isinstance(candidate, bool) and 1 < candidate < n:
            counts["factor_divisions"] += 1
            quotient, remainder = divmod(n, candidate)
            if remainder == 0:
                counts["factor_products"] += 1
                if quotient > 1 and candidate*quotient == n:
                    pair = [max(candidate, quotient), min(candidate, quotient)]
        if measure:
            verification_ns += perf_counter_ns()-tick
        return pair

    def covered(through):
        coverage["checked_through"] = through
        coverage["positions_covered"] = max(0, through-start+1)
        coverage["window_complete"] = end is not None and through >= end
        coverage["interval_complete"] = through >= domain_high
        coverage["next_sum"] = None if coverage["interval_complete"] else through+1

    def finish(status="unknown", method=None, reason="bounded_search_exhausted", pair=None):
        declared = asdict(budget)
        declared["pm1_bases"] = list(declared["pm1_bases"])
        result = {"N": str(n), "status": status, "factors": pair,
                  "p": pair[0] if pair else None, "q": pair[1] if pair else None,
                  "method": method, "reason": reason, "stages": stages,
                  "counts": counts, "budget": declared, "coverage": coverage,
                  "next_sum": coverage["next_sum"]}
        if measure:
            result["measurements"] = {
                "clock": "time.perf_counter_ns",
                "elapsed_ns": perf_counter_ns()-started,
                "stages": stage_times,
                "verification_ns": verification_ns,
                "residue": residue_measurements,
                "boundary": (
                    "Elapsed time includes argument validation, initial sum-bound "
                    "arithmetic, and reporting overhead beyond stage timings. "
                    "Stage times are inclusive. verification_ns is a subset of "
                    "stage time; residue candidate_verify_ns includes its central "
                    "verification. Index lookup/build includes actual cache lookup "
                    "and any cold build. Conventional stage timings include their "
                    "module loading, schedule preparation, search, and verification. "
                    "Subtimings must not be added again to inclusive stage times."
                ),
            }
        return result

    if expired():
        return finish(reason="deadline")

    before = begin()
    for candidate in known_divisors:
        if expired():
            record("known_divisors", before, "unknown", "deadline")
            return finish(reason="deadline")
        counts["known_divisors_checked"] += 1
        pair = verify(candidate)
        if pair:
            record("known_divisors", before, "factor", "verified_proper_factor",
                   witness={"candidate": candidate})
            return finish("factored", "known_divisors", "verified_proper_factor", pair)
    record("known_divisors", before, "complete" if known_divisors else "skipped",
           "candidates_exhausted" if known_divisors else "not_supplied")

    before = begin()
    if root < 2:
        record("trivial_checks", before, "prime", "exhaustive_trial_division",
               {"trial_through": root, "nontrivial_divisor_range_empty": True})
        return finish("prime", "trial_division", "exhaustive_trial_division")
    counts["even_remainder_tests"] += 1
    if n % 2 == 0:
        pair = verify(2)
        record("trivial_checks", before, "factor", "even", witness={"divisor": 2})
        return finish("factored", "even", "verified_proper_factor", pair)
    counts["square_tests"] += 1
    if root*root == n:
        pair = verify(root)
        record("trivial_checks", before, "factor", "perfect_square", witness={"root": root})
        return finish("factored", "perfect_square", "verified_proper_factor", pair)
    record("trivial_checks", before, "complete", "not_even_or_square")

    before = begin()
    unit = True
    for prime, _ in DECLARED_COMPONENTS:
        if expired():
            record("base_prime_gcds", before, "unknown", "deadline")
            return finish(reason="deadline")
        divisor = gcd(n, prime)
        counts["base_prime_gcds"] += 1
        if divisor > 1:
            pair = verify(divisor)
            if pair:
                record("base_prime_gcds", before, "factor", "verified_proper_factor",
                       witness={"prime": prime, "gcd": divisor})
                return finish("factored", "base_prime_gcds", "verified_proper_factor", pair)
            unit = False
    record("base_prime_gcds", before, "complete", "unit" if unit else "nonunit",
           {"base_primes": [p for p, _ in DECLARED_COMPONENTS], "unit": unit})

    before = begin()
    limit = min(root, budget.trial_limit)
    for divisor in range(3, limit+1, 2):
        if expired():
            record("trial_division", before, "unknown", "deadline",
                   {"trial_limit": budget.trial_limit, "last_odd_divisor": divisor-2})
            return finish(reason="deadline")
        counts["trial_divisions"] += 1
        if n % divisor == 0:
            pair = verify(divisor)
            record("trial_division", before, "factor", "verified_proper_factor",
                   {"trial_limit": budget.trial_limit}, {"divisor": divisor})
            return finish("factored", "trial_division", "verified_proper_factor", pair)
    if limit >= root:
        record("trial_division", before, "prime", "exhaustive_trial_division",
               {"trial_limit": budget.trial_limit, "trial_through": root})
        return finish("prime", "trial_division", "exhaustive_trial_division")
    record("trial_division", before, "complete" if limit >= 3 else "skipped",
           "trial_limit", {"trial_limit": budget.trial_limit, "odd_divisors_through": limit})

    before = begin()
    if hint is None or budget.hint_candidates == 0:
        record("rounded_hint", before, "skipped", "not_supplied" if hint is None else "zero_budget")
    else:
        if expired():
            record("rounded_hint", before, "unknown", "deadline")
            return finish(reason="deadline")
        decoder = _load_module(str(Path(__file__).resolve().parent.parent /
                                   "residue-lifts" / "rounded_hints.py"))
        low, high = decoder.rounded_hint_interval(
            n, hint["value"], hint["error"], alpha=hint["alpha"],
            beta=hint["beta"], degree=hint["degree"])
        stride = 2 if hint["odd_only"] else 1
        first = low + ((1-low) % 2 if hint["odd_only"] else 0)
        parameters = dict(hint, candidate_interval=[low, high], stride=stride,
                          candidate_limit=budget.hint_candidates)
        available = max(0, (high-first)//stride+1)
        for candidate in range(first, min(high+1, first+stride*budget.hint_candidates), stride):
            if expired():
                record("rounded_hint", before, "unknown", "deadline", parameters,
                       extra={"next_candidate": candidate})
                return finish(reason="deadline")
            counts["hint_candidates_tested"] += 1
            pair = verify(candidate)
            if pair:
                record("rounded_hint", before, "factor", "verified_proper_factor", parameters,
                       {"candidate": candidate})
                return finish("factored", "rounded_hint", "verified_proper_factor", pair)
        hint_reason = "candidate_budget" if available > budget.hint_candidates else "candidates_exhausted"
        record("rounded_hint", before, "unknown", hint_reason, parameters,
               extra={"next_candidate": first+stride*budget.hint_candidates
                      if available > budget.hint_candidates else None,
                      "interval_complete": available <= budget.hint_candidates})

    before = begin()
    parameters = {"declared_components": [list(pair) for pair in DECLARED_COMPONENTS],
                  "position_limit": budget.sum_positions,
                  "candidate_limit": budget.sum_candidates,
                  "positions_are": "all integer values, without parity normalization"}
    if not has_remaining or not budget.sum_positions or not budget.sum_candidates or not unit:
        reason = "empty_interval" if not has_remaining else (
            "zero_budget" if not budget.sum_positions or not budget.sum_candidates else
            "unit_precondition_not_met")
        record("residue_window", before, "skipped", reason, parameters)
    else:
        if expired():
            record("residue_window", before, "unknown", "deadline", parameters)
            return finish(reason="deadline")
        tick = perf_counter_ns() if measure else 0
        engine = _residue_module()
        module_ns = perf_counter_ns()-tick if measure else 0
        moduli = _effective_moduli(n)
        cache_before = _shared_index.cache_info() if measure else None
        tick = perf_counter_ns() if measure else 0
        shared = _shared_index(moduli)
        build_ns = perf_counter_ns()-tick if measure else 0
        tick = perf_counter_ns() if measure else 0
        rows = shared.prepare(n)
        reporter = engine.SplitCRT.prepare(rows)
        prepare_ns = perf_counter_ns()-tick if measure else 0
        parameters.update({
            "effective_moduli": list(moduli), "period": prod(moduli),
            "local_row_sizes": [len(row) for row in rows.values],
            "crt_half_sizes": [len(reporter.alpha), len(reporter.beta)],
            "full_period_survivors": rows.full_residue_count,
            "index_flag_cells": sum(moduli),
            "index_binary_inverse_pairs": sum(map(len, shared.even_inverses)),
            "index_cache_entries_limit": INDEX_CACHE_LIMIT,
            "adaptive_predicate": "exactly equivalent to all declared prime powers",
        })
        if measure:
            residue_measurements = {
                "module_lookup_load_ns": module_ns,
                "index_lookup_build_ns": build_ns,
                "index_cache_hit": _shared_index.cache_info().hits > cache_before.hits,
                "prepare_ns": prepare_ns,
                "online_ns": 0,
                "candidate_verify_ns": 0,
                "selected_index_retained_bytes": engine.retained_bytes(shared),
                "per_n_reporter_retained_bytes": engine.retained_bytes(reporter),
            }
        iterator = reporter.candidates(start, end)
        reason = "window_complete"
        while True:
            if expired():
                reason = "deadline"
                break
            tick = perf_counter_ns() if measure else 0
            try:
                candidate = next(iterator)
            except StopIteration:
                if measure:
                    residue_measurements["online_ns"] += perf_counter_ns()-tick
                covered(end)
                if expired():
                    reason = "deadline"
                break
            if measure:
                residue_measurements["online_ns"] += perf_counter_ns()-tick
            counts["sum_candidates_generated"] += 1
            covered(candidate-1)
            if expired():
                reason = "deadline"
                break
            if counts["sum_candidates_tested"] >= budget.sum_candidates:
                reason = "candidate_budget"
                break
            tick = perf_counter_ns() if measure else 0
            counts["sum_candidates_tested"] += 1
            discriminant = candidate*candidate-4*n
            delta = isqrt(discriminant)
            counts["integer_square_roots"] += 1
            counts["square_tests"] += 1
            pair = None
            if delta*delta == discriminant and (candidate+delta) % 2 == 0:
                pair = verify((candidate+delta)//2)
            if measure:
                residue_measurements["candidate_verify_ns"] += perf_counter_ns()-tick
            covered(candidate)
            if pair:
                record("residue_window", before, "factor", "verified_proper_factor", parameters,
                       {"sum": candidate, "discriminant": discriminant, "difference": delta})
                return finish("factored", "residue_window", "verified_proper_factor", pair)
            if candidate == end:
                break
        if reason == "window_complete" and not coverage["interval_complete"]:
            reason = "position_budget"
        record("residue_window", before, "complete" if coverage["window_complete"] else "unknown",
               reason, parameters)
        if reason == "deadline":
            return finish(reason="deadline")

    helper_specs = (
        ("multiplied_fermat", "multiplied_fermat", (budget.multiplier_count, budget.multiplier_steps)),
        ("pollard_pm1", "pollard_pm1", (budget.pm1_bound, budget.pm1_bases)),
        ("pollard_brent", "pollard_brent", (budget.rho_steps, budget.rho_restarts)),
    )
    for stage_name, function_name, arguments in helper_specs:
        before = begin()
        if expired():
            record(stage_name, before, "unknown", "deadline")
            return finish(reason="deadline")
        helper = _load_module(str(Path(__file__).resolve().parent / "conventional_factors.py"))
        outcome = getattr(helper, function_name)(n, *arguments, deadline=deadline)
        for key, value in outcome["counts"].items():
            counts[stage_name+"_"+key] = counts.get(stage_name+"_"+key, 0)+value
        pair = verify(outcome["factor"]) if outcome["factor"] is not None else None
        extras = {"helper_counts": dict(outcome["counts"])}
        for key in ("preprocessing", "coverage"):
            if key in outcome:
                extras[key] = outcome[key]
        helper_reason = outcome["reason"]
        if outcome["factor"] is not None and pair is None:
            helper_reason = "unverified_helper_candidate"
        record(stage_name, before, "factor" if pair else (
            "skipped" if helper_reason == "zero_budget" else "unknown"),
            helper_reason, outcome["parameters"], outcome["witness"], extras)
        if pair:
            return finish("factored", stage_name, "verified_proper_factor", pair)
        if helper_reason == "deadline":
            return finish(reason="deadline")
    return finish()


__all__ = ["COSTS", "DECLARED_COMPONENTS", "SolverBudget", "solve_factor"]
