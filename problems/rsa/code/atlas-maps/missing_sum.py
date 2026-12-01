"""Bounded, exact factor-sum extraction with the existing prime-square index.

The arithmetic is over Python integers.  Only one fixed-width mask is live;
neither the input interval nor its full CRT residue set is materialized.
All search inputs are public.  A returned split is checked by multiplication,
and does not assert that either factor is prime.
"""

from functools import lru_cache
from math import isqrt
from time import perf_counter
import sys

from power_fiber_search import EXTENDED_PRIMES, WIDTH, HalfSumIndex


DEFAULT_MAX_BLOCKS = 64
DEFAULT_MAX_CANDIDATES = 256

COSTS = {
    "model": (
        "schoolbook bit operations; b=max bit length of N and interval endpoints; "
        "H=processed blocks, C=processed modular survivors; fixed primes 3..97, "
        "sparse prime-square lifts, dyadic screen, fixed W=4096 positions"
    ),
    "T_build": (
        "O(1) in b for the frozen reusable index; charged on a cold call. "
        "A supplied custom index has its own construction cost."
    ),
    "T_setup": (
        "O(b^2 log(b+2)) conservatively, including the initial integer square "
        "root, public bounds and fixed-chart row selection"
    ),
    "T_online": (
        "O((H+C+1)*b^2) conservatively at the fixed chart and mask width; "
        "H includes empty blocks, and C includes every extracted survivor"
    ),
    "T_verify": (
        "O(C*b^2 log(b+2)) conservatively for exact candidate square roots "
        "and O(b^2) for a final proper-factor/product check"
    ),
    "S_index": (
        "O(1) in b for the frozen shared index; index_reachable_bytes measures "
        "the reachable Python index object, excluding other module caches"
    ),
    "S_peak": (
        "shared index plus O(b+W+log(H+C+2)) workspace bits; collecting visited "
        "survivors adds O(C*b) output bits. Python object overhead is additional."
    ),
    "scope": (
        "A block/candidate cap is an operation budget, not a wall-time or "
        "polynomial-factoring guarantee. The default full odd-factor sum range "
        "can have Theta(N) positions; an arbitrary balanced range can have "
        "Theta(sqrt(N)) positions."
    ),
}


def _reachable_bytes(value, seen=None):
    """Reachable Python size, without traversing classes or module globals."""
    seen = set() if seen is None else seen
    if id(value) in seen:
        return 0
    seen.add(id(value))
    size = sys.getsizeof(value)
    if isinstance(value, dict):
        size += sum(_reachable_bytes(k, seen) + _reachable_bytes(v, seen)
                    for k, v in value.items())
    elif isinstance(value, (tuple, list)):
        size += sum(_reachable_bytes(v, seen) for v in value)
    elif hasattr(value, "__dict__"):
        size += _reachable_bytes(vars(value), seen)
    return size


@lru_cache(maxsize=1)
def default_missing_sum_index():
    # The default portfolio usually just used this same screen. Share it even
    # when this function is called first, instead of retaining two identical
    # prime-square indices. The progression layout index is also fixed in b.
    from progression_fibers import default_progressions
    shared = default_progressions().screen
    # Keep the measurement out of each warm query. The reported count is for
    # the arithmetic index, before this small accounting attribute is added.
    shared.missing_sum_reachable_bytes = _reachable_bytes(shared)
    return shared


def _budget(value, name):
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a nonnegative integer")


def search_missing_sum(n, *, sum_bounds=None, max_blocks=DEFAULT_MAX_BLOCKS,
                       max_candidates=DEFAULT_MAX_CANDIDATES, shared=None,
                       collect_candidates=False, stop_on_factor=True):
    """Return a verified proper split or an explicit bounded-search outcome.

    For odd N, search even sums S in the supplied inclusive interval, clipped
    to 2*ceil(sqrt(N)) <= S <= floor(N/3)+3. Without supplied endpoints this
    is the default range, traversed from its near-square end. Both caps are
    global for this call, including blocks with no survivors.

    Even and perfect-square shortcuts are independent factoring methods: they
    may return a split whose sum is outside ``sum_bounds``. Only the sum-search
    route is scoped by those endpoints. All splits satisfy 1 < q <= p < N.

    ``compatible_sums``, when requested, contains only visited modular
    survivors. It is a complete local list only when ``interval_complete``
    is true, and only for the effective interval. A modular survivor need not
    yield factors. Setting ``stop_on_factor=False`` keeps screening the same
    bounded interval after retaining the first verified factorization.

    Zero budgets still permit the even/square shortcuts and public bound
    checks, but do not build the index or screen a block.
    """
    started = perf_counter()
    if type(n) is not int or n < 2:
        raise ValueError("N must be an integer >= 2")
    _budget(max_blocks, "max_blocks")
    _budget(max_candidates, "max_candidates")
    if type(collect_candidates) is not bool or type(stop_on_factor) is not bool:
        raise ValueError("collection and stopping options must be booleans")
    if sum_bounds is not None:
        if (not isinstance(sum_bounds, (tuple, list)) or len(sum_bounds) != 2
                or any(type(x) is not int for x in sum_bounds)
                or not 0 <= sum_bounds[0] <= sum_bounds[1]):
            raise ValueError("sum_bounds must be inclusive integer endpoints 0 <= LOW <= HIGH")
        sum_bounds = tuple(sum_bounds)
    if shared is not None and not isinstance(shared, HalfSumIndex):
        raise ValueError("shared must be a HalfSumIndex")

    out = {
        "status": "unknown", "factors": None, "factor_sum": None,
        "method": "segmented_missing_sum", "reason": None,
        "sum_bounds": list(sum_bounds) if sum_bounds is not None else None,
        "effective_sum_bounds": None, "interval_complete": False,
        "max_blocks": max_blocks, "max_candidates": max_candidates,
        "block_width": shared.width if shared is not None else WIDTH,
        "blocks": 0, "half_sum_positions_screened": 0,
        "modular_survivors": 0, "candidates_tested": 0, "square_tests": 0,
        "bound_square_roots": 0, "factor_verifications": 0,
        "next_sum": None, "index_reachable_bytes": 0,
        "index_built_this_call": False, "costs": dict(COSTS),
    }
    if collect_candidates:
        out["compatible_sums"] = []
    timings = {"build_seconds": 0.0, "setup_seconds": 0.0,
               "online_seconds": 0.0, "verify_seconds": 0.0}
    search_started = None
    verification_before_search = 0.0

    def finish(reason, complete=False):
        now = perf_counter()
        out["reason"] = reason
        out["interval_complete"] = complete
        if search_started is None:
            timings["setup_seconds"] = max(
                0.0, now-started-timings["build_seconds"]-timings["verify_seconds"])
        else:
            timings["online_seconds"] = max(
                0.0, now-search_started-timings["verify_seconds"]+verification_before_search)
        out["timings"] = dict(timings, total_seconds=now-started)
        return out

    def accept(q, p, method):
        before = perf_counter()
        out["factor_verifications"] += 1
        valid = 1 < q <= p < n and q*p == n
        timings["verify_seconds"] += perf_counter()-before
        if valid and out["factors"] is None:
            out.update(status="factored", factors=[q, p], factor_sum=q+p, method=method)
        return valid

    if n % 2 == 0 and n > 2:
        if accept(2, n//2, "even_division"):
            return finish("proper_even_factor")
    root = isqrt(n)
    out["bound_square_roots"] += 1
    if root*root == n and accept(root, root, "perfect_square"):
        return finish("proper_square_factor")

    low = 2*(root + int(root*root < n))
    high = n//3 + 3
    if sum_bounds is not None:
        low, high = max(low, sum_bounds[0]), min(high, sum_bounds[1])
    # Every factor of an odd N is odd, so S=2*a. N=2 has an empty range.
    low += low % 2
    high -= high % 2
    out["effective_sum_bounds"] = [low, high]
    if low > high or n == 2:
        return finish("interval_exhausted", complete=True)
    out["next_sum"] = low
    if max_blocks == 0:
        return finish("block_budget")
    if max_candidates == 0:
        return finish("candidate_budget")

    if shared is None:
        from progression_fibers import default_progressions
        misses = default_progressions.cache_info().misses
        before = perf_counter()
        shared = default_missing_sum_index()
        if default_progressions.cache_info().misses != misses:
            timings["build_seconds"] = perf_counter()-before
            out["index_built_this_call"] = True
    out["index_reachable_bytes"] = getattr(shared, "missing_sum_reachable_bytes", None)
    if out["index_reachable_bytes"] is None:
        out["index_reachable_bytes"] = _reachable_bytes(shared)
        shared.missing_sum_reachable_bytes = out["index_reachable_bytes"]
    out["block_width"] = shared.width
    prepared = shared.prepare(n)
    start, last = low//2, high//2
    search_started = perf_counter()
    verification_before_search = timings["verify_seconds"]
    timings["setup_seconds"] = max(
        0.0, search_started-started-timings["build_seconds"]-verification_before_search)

    while start <= last:
        if out["blocks"] >= max_blocks:
            out["next_sum"] = 2*start
            return finish("block_budget")
        count = min(shared.width, last-start+1)
        mask = shared.block(prepared, start, count)
        out["blocks"] += 1
        out["half_sum_positions_screened"] += count
        out["modular_survivors"] += mask.bit_count()
        while mask:
            if out["candidates_tested"] >= max_candidates:
                bit = mask & -mask
                out["next_sum"] = 2*(start+bit.bit_length()-1)
                return finish("candidate_budget")
            bit = mask & -mask
            a = start+bit.bit_length()-1
            mask ^= bit
            out["candidates_tested"] += 1
            if collect_candidates:
                out["compatible_sums"].append(2*a)
            delta = a*a-n
            before = perf_counter()
            d = isqrt(delta)
            out["square_tests"] += 1
            square = d*d == delta
            timings["verify_seconds"] += perf_counter()-before
            if square and accept(a-d, a+d, "segmented_missing_sum"):
                if stop_on_factor:
                    # A factor witness ends the search; it is not a claim to
                    # have enumerated or excluded the whole supplied interval.
                    out["next_sum"] = None
                    return finish("verified_sum")
        start += count
        out["next_sum"] = 2*start if start <= last else None
    return finish("interval_exhausted", complete=True)
