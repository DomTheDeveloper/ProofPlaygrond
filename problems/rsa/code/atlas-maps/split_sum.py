"""Bounded factor-sum search through the published residue-lifts SplitCRT.

All inputs are public.  This adapter reuses the existing reporter, and keeps
its shared index, half-table construction, empty-period traversal, and emitted
candidate work under separate explicit limits.  It adds no factoring-complexity
claim.  A returned proper split need not consist of primes.
"""

from functools import lru_cache
from hashlib import sha256
import importlib.util
from math import gcd, isqrt
from pathlib import Path
import sys
from time import perf_counter


DEFAULT_MODULI = (32, 9, 25, 49, 11, 13)

COSTS = {
    "model": (
        "conservative schoolbook bit operations; b bounds the bit lengths of N, "
        "the endpoints and the CRT period; k moduli, L=sum(moduli); A<=B are "
        "half-table entry counts; J processed period pieces; C tested survivors"
    ),
    "T_build": (
        "O((L+k^2)*b^2*log(b+2)) conservatively for a cold reusable SharedIndex; "
        "warm calls reuse the most recently used shared index"
    ),
    "T_setup": (
        "O((L+k*(A+B)+(A+B)*log(A+B+2))*b^2*log(b+2)) conservatively; "
        "includes exact local rows, half-table construction, sorting and size accounting"
    ),
    "T_online": (
        "O((J*(k+A*log(B+2))+C*log(A+2))*b^2) conservatively; "
        "each started period piece scans A rows even when it emits no candidates"
    ),
    "T_verify": (
        "O((C+1)*b^2*log(b+2)) conservatively for discriminant square roots "
        "and proper-factor multiplication checks; shortcut GCDs are setup work"
    ),
    "S_index": (
        "O(L*b) bits per cached SharedIndex, conservatively; measured retained "
        "Python bytes are reported separately from packed flag bytes"
    ),
    "S_peak": (
        "cached shared indices plus O((L+A+B+k)*b) workspace bits, conservatively, "
        "including transient half lists and the range heap; retained object bytes "
        "are measured, process peak RSS is not"
    ),
    "scope": (
        "Budgets bound declared operations and allocations, not wall time or "
        "general factoring complexity. Exhaustion concerns only the supplied interval. "
        "Half-table memory is not claimed to equal total search time."
    ),
}


@lru_cache(maxsize=1)
def _engine():
    """Load a hyphenated sibling directory without changing global sys.path."""
    path = Path(__file__).resolve().parent.parent / "residue-lifts" / "engine.py"
    name = "_rsa_split_sum_engine_" + sha256(str(path).encode()).hexdigest()[:16]
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load residue-lifts engine from {path}")
    module = importlib.util.module_from_spec(spec)
    # Dataclasses inspect sys.modules while the module body is executed.
    sys.modules[name] = module
    loaded = False
    try:
        spec.loader.exec_module(module)
        loaded = True
    finally:
        if not loaded:
            sys.modules.pop(name, None)
    return module


@lru_cache(maxsize=1)
def _shared_index(moduli):
    engine = _engine()
    shared = engine.SharedIndex.build(moduli)
    return shared, engine.retained_bytes(shared)


def _half_entry_counts(rows):
    """Predict the exact greedy SplitCRT split before materializing its halves."""
    counts = [1, 1]
    for i in sorted(range(len(rows.moduli)),
                    key=lambda j: len(rows.values[j]), reverse=True):
        side = 0 if counts[0] <= counts[1] else 1
        counts[side] *= len(rows.values[i])
    return tuple(sorted(counts))


def _budget(value, name):
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a nonnegative integer")


def search_split_sum(n, low, high, *, moduli=DEFAULT_MODULI,
                     max_half_entries=100000, max_candidates=256,
                     max_period_pieces=2, max_modulus_sum=10000):
    """Return a verified proper split or an explicit bounded-search outcome.

    The inclusive interval must have integer endpoints 1 <= low <= high.
    Candidate and period-piece limits are global across this call.  The half
    entry limit applies separately to each table, and therefore also bounds
    the rows scanned at the start of every piece.  The shared-index setup is
    rejected before construction when sum(moduli) exceeds max_modulus_sum.

    Even, square, and proper modulus-GCD shortcuts are independent methods:
    they can return a split whose sum is outside the supplied interval.  Zero
    query budgets still permit these shortcuts but do not construct an index.
    Reaching a budget is inconclusive; complete exhaustion establishes only
    that no factorization has its sum inside this supplied interval.

    scanned_sum_bounds records a contiguous prefix whose modular survivors
    have all been tested.  A partially consumed period is not called complete.
    No prime labels, private factor measurements, or oracle answers are inputs.
    """
    started = perf_counter()
    if type(n) is not int or n < 2:
        raise ValueError("N must be an integer >= 2")
    if type(low) is not int or type(high) is not int or not 1 <= low <= high:
        raise ValueError("Require inclusive integer endpoints 1 <= low <= high")
    for name, value in (("max_half_entries", max_half_entries),
                        ("max_candidates", max_candidates),
                        ("max_period_pieces", max_period_pieces),
                        ("max_modulus_sum", max_modulus_sum)):
        _budget(value, name)
    if not isinstance(moduli, (tuple, list)) or not moduli or any(
            type(m) is not int or m < 2 for m in moduli):
        raise ValueError("moduli must be a nonempty tuple/list of integers >= 2")
    moduli = tuple(moduli)
    out = {
        "status": "unknown", "factors": None, "factor_sum": None,
        "method": "split_crt_missing_sum", "reason": None,
        "sum_bounds": [low, high], "scanned_sum_bounds": None,
        "interval_complete": False, "next_sum": low,
        "moduli": list(moduli), "modulus_sum": sum(moduli), "period": None,
        "max_modulus_sum": max_modulus_sum, "max_half_entries": max_half_entries,
        "max_candidates": max_candidates, "max_period_pieces": max_period_pieces,
        "half_entries": None, "half_tables_built": False, "full_crt_classes": None,
        "period_pieces_started": 0, "period_pieces_completed": 0,
        "alpha_rows_scanned": 0, "range_bisects": 0,
        "candidates_tested": 0, "square_tests": 0, "factor_verifications": 0,
        "modulus_gcds": 0, "initial_square_roots": 0,
        "last_candidate": None, "index_built_this_call": False,
        "index_reachable_bytes": 0, "index_raw_payload_bytes": 0,
        "retained_working_bytes": 0, "costs": dict(COSTS),
    }
    timings = {"build_seconds": 0.0, "setup_seconds": 0.0,
               "online_seconds": 0.0, "verify_seconds": 0.0}
    search_started = None
    verification_before_search = 0.0

    def finish(reason, complete=False):
        now = perf_counter()
        out["reason"] = reason
        out["interval_complete"] = complete
        if complete:
            out["scanned_sum_bounds"] = [low, high]
            out["next_sum"] = None
        if search_started is None:
            timings["setup_seconds"] = max(
                0.0, now-started-timings["build_seconds"]-timings["verify_seconds"])
        else:
            timings["online_seconds"] = max(
                0.0, now-search_started-timings["verify_seconds"]+verification_before_search)
        out["timings"] = dict(timings, total_seconds=now-started)
        return out

    def accept(a, b, method):
        before = perf_counter()
        q, p = sorted((a, b))
        out["factor_verifications"] += 1
        valid = 1 < q <= p < n and q*p == n
        if valid:
            out.update(status="factored", factors=[q, p], factor_sum=q+p, method=method)
        timings["verify_seconds"] += perf_counter()-before
        return valid

    if n % 2 == 0 and n > 2 and accept(2, n//2, "even_division"):
        return finish("proper_even_factor")
    root = isqrt(n)
    out["initial_square_roots"] += 1
    if root*root == n and accept(root, root, "perfect_square"):
        return finish("proper_square_factor")
    if out["modulus_sum"] > max_modulus_sum:
        return finish("setup_budget")
    period = 1
    for modulus in moduli:
        if gcd(period, modulus) != 1:
            raise ValueError("moduli must be pairwise coprime")
        period *= modulus
    out["period"] = period
    nonunit = False
    for modulus in moduli:
        d = gcd(n, modulus)
        out["modulus_gcds"] += 1
        if 1 < d < n and accept(d, n//d, "public_modulus_gcd"):
            return finish("proper_modulus_factor")
        nonunit |= d != 1
    if nonunit:
        return finish("nonunit_modulus")
    if max_candidates == 0:
        return finish("candidate_budget")
    if max_period_pieces == 0:
        return finish("period_piece_budget")
    if max_half_entries == 0:
        return finish("half_entry_budget")

    build_started = perf_counter()
    misses = _shared_index.cache_info().misses
    shared, shared_bytes = _shared_index(moduli)
    out["index_built_this_call"] = _shared_index.cache_info().misses > misses
    timings["build_seconds"] = perf_counter()-build_started
    engine = _engine()
    out["index_reachable_bytes"] = shared_bytes
    out["index_raw_payload_bytes"] = shared.raw_payload_bytes()
    rows = shared.prepare(n)
    predicted = _half_entry_counts(rows)
    out["half_entries"] = list(predicted)
    out["full_crt_classes"] = rows.full_residue_count
    if max(predicted) > max_half_entries:
        out["retained_working_bytes"] = engine.retained_bytes((shared, rows))
        return finish("half_entry_budget")
    prepared = engine.SplitCRT.prepare(rows)
    out["half_tables_built"] = True
    if (len(prepared.alpha), len(prepared.beta)) != predicted:
        raise RuntimeError("SplitCRT partition changed; update its pre-allocation guard")
    out["retained_working_bytes"] = engine.retained_bytes((shared, rows, prepared))
    search_started = perf_counter()
    verification_before_search = timings["verify_seconds"]
    timings["setup_seconds"] = max(
        0.0, search_started-started-timings["build_seconds"]-timings["verify_seconds"])

    next_low = low
    while next_low <= high:
        if out["period_pieces_started"] >= max_period_pieces:
            return finish("period_piece_budget")
        piece_high = min(high, (next_low//period+1)*period-1)
        out["period_pieces_started"] += 1
        # Existing candidates() initializes its heap by examining every alpha
        # and performing two bisects for each of the two carry possibilities.
        out["alpha_rows_scanned"] += len(prepared.alpha)
        out["range_bisects"] += 4*len(prepared.alpha)
        for s in prepared.candidates(next_low, piece_high):
            out["candidates_tested"] += 1
            out["last_candidate"] = s
            out["scanned_sum_bounds"] = [low, s]
            out["next_sum"] = s+1
            verify_started = perf_counter()
            if s*s >= 4*n:
                out["square_tests"] += 1
            factors = engine.decode_sum(n, s)
            timings["verify_seconds"] += perf_counter()-verify_started
            if factors is not None and accept(*factors, "exact_discriminant_split_crt"):
                if s == piece_high:
                    out["period_pieces_completed"] += 1
                return finish("exact_factor_sum", complete=s == high)
            if out["candidates_tested"] >= max_candidates:
                if s == piece_high:
                    out["period_pieces_completed"] += 1
                return finish("interval_exhausted" if s == high else "candidate_budget",
                              complete=s == high)
        out["period_pieces_completed"] += 1
        out["scanned_sum_bounds"] = [low, piece_high]
        next_low = piece_high+1
        out["next_sum"] = next_low
    return finish("interval_exhausted", complete=True)
