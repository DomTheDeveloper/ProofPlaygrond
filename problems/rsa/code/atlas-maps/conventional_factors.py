"""Small, deterministic, budgeted factor searches using only the standard library.

These routines return a *proper divisor*, never a claim of complete factoring.
Every reported divisor is checked against ``n`` before return.  A search miss is
an exhausted budget, not evidence that no factor exists.

``deadline`` is an optional absolute ``time.perf_counter()`` value.  Checks are
cooperative: a single Python big-integer operation cannot be interrupted.  No
elapsed times are included in the result.  Without a deadline, inputs determine
the result, counters, seeds, and witnesses exactly.

Preprocessing is explicit and bounded.  Prime-power schedules and squarefree
prefixes each have a two-entry process cache, with hard size limits below.
The ``preprocessing`` field reports logical cold-build sizes/work; cache warmth
does not change that field.  The ``counts`` field counts actual search operations
(including recovery operations), rather than claiming to count CPU instructions.

References: Pollard, Proc. Cambridge Philos. Soc. 76 (1974), 521--528;
Brent, BIT 20 (1980), 176--184.  The multiplier routine is a bounded Fermat
search, not an implementation of Lehman's complete N**(1/3) schedule.
"""

from collections import OrderedDict
import importlib.util
from math import gcd, isfinite, isqrt
from operator import index
from pathlib import Path
from time import perf_counter


PM1_MAX_BOUND = 10_000_000
MAX_MULTIPLIERS = 100_000
PREPROCESS_CACHE_ENTRIES = 2
PM1_CHECKPOINT_PRIMES = 16
BRENT_BATCH = 64
MULTIPLIER_SIEVE_WIDTH = 256

_prime_power_cache = OrderedDict()
_squarefree_cache = OrderedDict()
_sum_window_module = None
_sum_window_index = None


def _sum_windows(deadline):
    """One bounded, lazily built index from the existing residue implementation."""
    global _sum_window_module, _sum_window_index
    _check_deadline(deadline)
    if _sum_window_module is None:
        path = Path(__file__).with_name("residues.py")
        spec = importlib.util.spec_from_file_location(
            "_rsa_conventional_residue_windows", path)
        if spec is None or spec.loader is None:
            raise ImportError("cannot load the adjacent residues.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        _sum_window_module = module
    _check_deadline(deadline)
    if _sum_window_index is None:
        _sum_window_index = _sum_window_module.SumWindowIndex(
            width=MULTIPLIER_SIEVE_WIDTH)
    _check_deadline(deadline)
    metadata = {
        "accounting": "logical cold index; one bounded shared instance is cached",
        "width": _sum_window_index.width,
        "moduli": [ell for ell, _, _ in _sum_window_index.tables],
        "product_rows": sum(len(rows) for _, _, rows in _sum_window_index.tables),
        "stored_mask_bits": sum(mask.bit_length()
                                for _, _, rows in _sum_window_index.tables
                                for mask in rows),
        "packed_payload_bytes": sum((mask.bit_length() + 7) // 8
                                    for _, _, rows in _sum_window_index.tables
                                    for mask in rows),
        "python_object_overhead_included": False,
        "cache_entries_limit": 1,
    }
    return _sum_window_module, _sum_window_index, metadata


class _DeadlineReached(Exception):
    pass


def _check_deadline(deadline):
    if deadline is not None and perf_counter() >= deadline:
        raise _DeadlineReached


def _arguments(n, deadline):
    n = index(n)
    if n < 2:
        raise ValueError("n must be an integer >= 2")
    if deadline is not None:
        deadline = float(deadline)
        if not isfinite(deadline):
            raise ValueError("deadline must be finite or None")
    return n, deadline


def _nonnegative(value, name):
    value = index(value)
    if value < 0:
        raise ValueError(name + " must be nonnegative")
    return value


def _proper(n, d):
    return d if 1 < d < n and n % d == 0 else None


def _result(method, parameters, counts, reason, factor=None, witness=None,
            preprocessing=None, coverage=None):
    result = {
        "method": method,
        "factor": factor,
        "reason": reason,
        "parameters": parameters,
        "counts": counts,
        "witness": witness,
    }
    if preprocessing is not None:
        result["preprocessing"] = preprocessing
    if coverage is not None:
        result["coverage"] = coverage
    return result


def _cache_put(cache, key, value):
    cache[key] = value
    cache.move_to_end(key)
    while len(cache) > PREPROCESS_CACHE_ENTRIES:
        cache.popitem(last=False)


def _prime_power_schedule(bound, deadline):
    """Return (prime, maximal prime power <= bound, exponent) triples.

    On an interrupted cold build no partial index is retained.  The metadata is
    the deterministic logical work of a cold build, whether or not cached.
    """
    _check_deadline(deadline)
    if bound in _prime_power_cache:
        value = _prime_power_cache[bound]
        _prime_power_cache.move_to_end(bound)
        return value
    sieve = bytearray(b"\x01") * (bound + 1)
    sieve[0:2] = b"\x00\x00"
    marks = 0
    for p in range(2, isqrt(bound) + 1):
        _check_deadline(deadline)
        if sieve[p]:
            number = (bound - p * p) // p + 1
            sieve[p * p::p] = bytes(number)
            marks += number
    schedule = []
    prime_power_multiplications = 0
    for p in range(2, bound + 1):
        if p & 4095 == 0:
            _check_deadline(deadline)
        if sieve[p]:
            power, exponent = p, 1
            while power <= bound // p:
                power *= p
                exponent += 1
                prime_power_multiplications += 1
            schedule.append((p, power, exponent))
    _check_deadline(deadline)
    metadata = {
        "accounting": "logical cold build; a bounded cache may avoid it",
        "sieve_slots": bound + 1,
        "sieve_mark_writes": marks,
        "sieve_scan_positions": max(0, bound - 1),
        "prime_power_multiplications": prime_power_multiplications,
        "prime_count": len(schedule),
        "cache_entries_limit": PREPROCESS_CACHE_ENTRIES,
        "bound_limit": PM1_MAX_BOUND,
    }
    value = (tuple(schedule), metadata)
    _cache_put(_prime_power_cache, bound, value)
    return value


def pollard_pm1(n, bound, bases, deadline=None):
    """Try Pollard p-1 stage 1 for explicit bases and exponent lcm(1,...,bound).

    ``bases`` is a finite iterable of integers, not a number of random bases.
    The lcm itself is never constructed: one modular power is applied for each
    maximal prime power <= bound.  Checkpoints group at most 16 primes.  If a
    checkpoint saturates both factors, its saved starting state is replayed one
    prime at a time, including the individual steps within a prime power.

    ``pow_calls`` includes replay calls; ``pow_exponent_bits`` is the exact sum
    of their exponent bit lengths, not a purported count of internal modular
    multiplications.  ``prime_powers_applied`` counts only the forward schedule.
    For t bases the main modular-exponent bit work is O(t*bound), with bounded
    checkpoint replay; the sieve uses O(bound) bytes before its temporary array
    is released.  Bounds above PM1_MAX_BOUND return ``setup_limit``.
    """
    n, deadline = _arguments(n, deadline)
    bound = _nonnegative(bound, "bound")
    bases = tuple(index(base) for base in bases)
    parameters = {
        "bound": bound,
        "bases": list(bases),
        "checkpoint_primes": PM1_CHECKPOINT_PRIMES,
        "exponent_schedule": "maximal prime powers <= bound; lcm(1,...,bound)",
        "index_bound_limit": PM1_MAX_BOUND,
    }
    counts = dict.fromkeys((
        "bases_started", "bases_finished", "pow_calls", "pow_exponent_bits",
        "prime_powers_applied", "gcd_calls", "checkpoints", "saturated_blocks",
        "replay_pow_calls", "replay_gcd_calls", "replay_prime_steps",
    ), 0)
    preprocessing = None

    def finish(reason, d=None, witness=None):
        return _result("pollard_pm1", parameters, counts, reason, d, witness,
                       preprocessing=preprocessing)

    def power(a, exponent, replay=False):
        _check_deadline(deadline)
        value = pow(a, exponent, n)
        counts["pow_calls"] += 1
        counts["pow_exponent_bits"] += exponent.bit_length()
        if replay:
            counts["replay_pow_calls"] += 1
            counts["replay_prime_steps"] += 1
        return value

    def check(a, replay=False):
        _check_deadline(deadline)
        d = gcd(a, n)
        counts["gcd_calls"] += 1
        if replay:
            counts["replay_gcd_calls"] += 1
        return d

    if bound < 2 or not bases:
        return finish("zero_budget")
    if bound > PM1_MAX_BOUND:
        return finish("setup_limit")
    try:
        _check_deadline(deadline)
        schedule, index_metadata = _prime_power_schedule(bound, deadline)
        preprocessing = dict(index_metadata)
        for base in bases:
            _check_deadline(deadline)
            counts["bases_started"] += 1
            a = base % n
            d = check(a)
            if _proper(n, d):
                return finish("factor", d, {
                    "kind": "base_gcd", "base": base, "gcd_operand": a,
                })
            if d == n:
                counts["bases_finished"] += 1
                continue
            for start in range(0, len(schedule), PM1_CHECKPOINT_PRIMES):
                block = schedule[start:start + PM1_CHECKPOINT_PRIMES]
                saved = a
                for p, prime_power, exponent in block:
                    a = power(a, prime_power)
                    counts["prime_powers_applied"] += 1
                d = check(a - 1)
                counts["checkpoints"] += 1
                if _proper(n, d):
                    return finish("factor", d, {
                        "kind": "checkpoint_gcd", "base": base,
                        "residue": a, "gcd_operand": a - 1,
                        "first_prime": block[0][0], "last_prime": block[-1][0],
                    })
                if d == n:
                    counts["saturated_blocks"] += 1
                    replay = saved
                    saturated = False
                    for p, prime_power, exponent in block:
                        for step in range(1, exponent + 1):
                            replay = power(replay, p, replay=True)
                            d = check(replay - 1, replay=True)
                            if _proper(n, d):
                                return finish("factor", d, {
                                    "kind": "saturation_replay_gcd", "base": base,
                                    "residue": replay, "gcd_operand": replay - 1,
                                    "prime": p, "prime_power_step": step,
                                    "first_prime": block[0][0],
                                    "last_prime": block[-1][0],
                                })
                            if d == n:
                                saturated = True
                                break
                        if saturated:
                            break
                    # Once the residue is 1 modulo n, further powers cannot split it.
                    break
            counts["bases_finished"] += 1
        return finish("pminus1_no_split")
    except _DeadlineReached:
        return finish("deadline")


def pollard_brent(n, max_steps, restarts, deadline=None):
    """Bounded Brent-style Pollard rho with reproducible polynomial choices.

    Every evaluation f(x)=(x*x+c)%n counts against the *global* max_steps,
    including the initial cycle advances.  The remaining budget is shared by
    ceiling division over remaining restarts.  Restart i (zero-based) uses
    y=(i+2)%n and c=(2*i+1)%n, replacing a zero seed or constant with 1.

    A batch retains at most 64 differences.  If its gcd is n, their individual
    gcds recover a proper factor when possible, without recomputing f.  These
    recovery gcds are counted, even when the last allowed f evaluation has been
    used.  Storage is O(64*log(n)) bits and all search arithmetic counts are
    O(max_steps + restarts_started).  Failure is not an exclusion certificate.
    """
    n, deadline = _arguments(n, deadline)
    max_steps = _nonnegative(max_steps, "max_steps")
    restarts = _nonnegative(restarts, "restarts")
    parameters = {
        "max_steps": max_steps, "restarts": restarts, "batch_size": BRENT_BATCH,
        "seed_schedule": "restart i: y=(i+2)%n, c=(2*i+1)%n; zero becomes 1",
        "step_budget_scope": "global across all restarts and cycle advances",
        "saturation_recovery": "gcd of saved batch differences; no new f evaluations",
    }
    counts = dict.fromkeys((
        "restarts_started", "restarts_finished", "f_evaluations", "gcd_calls",
        "batch_products", "batches", "saturated_batches", "replay_gcd_calls",
        "backtrack_f_evaluations", "restart_budget_exhaustions",
    ), 0)

    def finish(reason, d=None, witness=None):
        return _result("pollard_brent", parameters, counts, reason, d, witness)

    if max_steps == 0 or restarts == 0:
        return finish("zero_budget")
    try:
        _check_deadline(deadline)
        d = gcd(2, n)
        counts["gcd_calls"] += 1
        if _proper(n, d):
            return finish("factor", d, {"kind": "even_gcd", "gcd_operand": 2})
        for restart in range(restarts):
            _check_deadline(deadline)
            remaining = max_steps - counts["f_evaluations"]
            if remaining <= 0:
                return finish("rho_step_budget")
            allotment = (remaining + restarts - restart - 1) // (restarts - restart)
            end = counts["f_evaluations"] + allotment
            counts["restarts_started"] += 1
            seed = (restart + 2) % n or 1
            c = (2 * restart + 1) % n or 1
            d = gcd(seed, n)
            counts["gcd_calls"] += 1
            if _proper(n, d):
                return finish("factor", d, {
                    "kind": "seed_gcd", "restart": restart,
                    "seed": seed, "constant": c, "gcd_operand": seed,
                })
            y, r = seed, 1
            saturated = False
            while counts["f_evaluations"] < end and not saturated:
                x = y
                # Advance to the next block of the exponentially growing cycle.
                advanced = 0
                while advanced < r and counts["f_evaluations"] < end:
                    _check_deadline(deadline)
                    y = (y * y + c) % n
                    counts["f_evaluations"] += 1
                    advanced += 1
                if advanced < r:
                    break
                offset = 0
                while offset < r and counts["f_evaluations"] < end:
                    q = 1
                    differences = []
                    amount = min(BRENT_BATCH, r - offset,
                                 end - counts["f_evaluations"])
                    for _ in range(amount):
                        _check_deadline(deadline)
                        y = (y * y + c) % n
                        counts["f_evaluations"] += 1
                        difference = abs(x - y)
                        differences.append(difference)
                        q = (q * difference) % n
                        counts["batch_products"] += 1
                    _check_deadline(deadline)
                    d = gcd(q, n)
                    counts["gcd_calls"] += 1
                    counts["batches"] += 1
                    offset += amount
                    if _proper(n, d):
                        return finish("factor", d, {
                            "kind": "batch_gcd", "restart": restart,
                            "seed": seed, "constant": c, "x": x, "y": y,
                            "gcd_operand": q, "batch_length": amount,
                        })
                    if d == n:
                        counts["saturated_batches"] += 1
                        for position, difference in enumerate(differences):
                            _check_deadline(deadline)
                            d = gcd(difference, n)
                            counts["gcd_calls"] += 1
                            counts["replay_gcd_calls"] += 1
                            if _proper(n, d):
                                return finish("factor", d, {
                                    "kind": "saturation_saved_difference_gcd",
                                    "restart": restart, "seed": seed,
                                    "constant": c, "x": x, "y": y,
                                    "gcd_operand": difference,
                                    "batch_position": position,
                                    "batch_length": amount,
                                })
                        saturated = True
                        break
                r *= 2
            if counts["f_evaluations"] >= end:
                counts["restart_budget_exhaustions"] += 1
            counts["restarts_finished"] += 1
        if counts["f_evaluations"] >= max_steps:
            return finish("rho_step_budget")
        return finish("rho_restarts_exhausted")
    except _DeadlineReached:
        return finish("deadline")


def _squarefree_prefix(count, deadline):
    _check_deadline(deadline)
    if count in _squarefree_cache:
        value = _squarefree_cache[count]
        _squarefree_cache.move_to_end(count)
        return value
    # Multiples of d^2, d>=2, cover at most 3/4 of [1,limit], by
    # sum_{d>=2} 1/d^2 <= 1/4 + integral_2^infinity x^-2 dx = 3/4.
    # Thus this finite sieve contains at least count squarefree integers.
    limit = 4 * count
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0] = 0
    marks = 0
    for d in range(2, isqrt(limit) + 1):
        _check_deadline(deadline)
        square = d * d
        number = limit // square
        flags[square::square] = bytes(number)
        marks += number
    prefix = []
    for k in range(1, limit + 1):
        if k & 4095 == 0:
            _check_deadline(deadline)
        if flags[k]:
            prefix.append(k)
            if len(prefix) == count:
                break
    if len(prefix) != count:
        raise ArithmeticError("squarefree prefix bound failed")
    _check_deadline(deadline)
    metadata = {
        "accounting": "logical cold build; a bounded cache may avoid it",
        "sieve_slots": limit + 1,
        "sieve_mark_writes": marks,
        "sieve_scan_positions": prefix[-1],
        "multiplier_count": count,
        "cache_entries_limit": PREPROCESS_CACHE_ENTRIES,
        "count_limit": MAX_MULTIPLIERS,
    }
    value = (tuple(prefix), metadata)
    _cache_put(_squarefree_cache, count, value)
    return value


def _multiplied_fermat(n, count, steps, deadline=None, *, use_sieve):
    n, deadline = _arguments(n, deadline)
    count = _nonnegative(count, "count")
    steps = _nonnegative(steps, "steps")
    use_sieve = bool(use_sieve and n % 2)
    parameters = {
        "count": count, "steps_per_multiplier": steps,
        "multiplier_sequence": "first positive squarefree integers, including 1",
        "multiplier_count_limit": MAX_MULTIPLIERS,
        "coordinate": "A with A^2-4*k*n=B^2", "scale": 4,
        "backend": "residue_sieve" if use_sieve else "scalar",
    }
    counts = dict.fromkeys((
        "multipliers_started", "multipliers_finished", "square_tests",
        "isqrt_calls", "gcd_calls", "square_witnesses",
        "trivial_square_witnesses", "nonunit_multipliers",
        "raw_positions_covered", "candidates_emitted", "candidate_next_calls",
        "sieve_blocks", "sieve_parity_positions", "sieve_row_selections",
    ), 0)
    preprocessing = None
    coverage = []

    def finish(reason, d=None, witness=None):
        return _result("multiplied_fermat", parameters, counts, reason, d, witness,
                       preprocessing=preprocessing, coverage=coverage)

    def check(operand):
        _check_deadline(deadline)
        d = gcd(operand, n)
        counts["gcd_calls"] += 1
        return d

    if count == 0 or steps == 0:
        return finish("zero_budget")
    if count > MAX_MULTIPLIERS:
        return finish("setup_limit")
    try:
        _check_deadline(deadline)
        multipliers, index_metadata = _squarefree_prefix(count, deadline)
        preprocessing = dict(index_metadata)
        windows_module = shared = None
        if use_sieve:
            windows_module, shared, window_metadata = _sum_windows(deadline)
            preprocessing["sum_window_index"] = window_metadata

        class CountedWindows:
            """Per-product selection with the existing shared block masks."""
            def __init__(self, product):
                self.width = shared.width
                self.product = product
                self.selected = None

            def prepare(self, product):
                if product != self.product:
                    raise ArithmeticError("product changed inside a multiplier window")
                if self.selected is None:
                    _check_deadline(deadline)
                    self.selected = shared.prepare(product)
                    counts["sieve_row_selections"] += len(self.selected)
                return self.selected

            def block(self, selected, first_sum, amount):
                _check_deadline(deadline)
                mask = shared.block(selected, first_sum, amount)
                counts["sieve_blocks"] += 1
                counts["sieve_parity_positions"] += amount
                return mask

        for k in multipliers:
            _check_deadline(deadline)
            counts["multipliers_started"] += 1
            d = check(k)
            if _proper(n, d):
                return finish("factor", d, {
                    "kind": "multiplier_gcd", "multiplier": k, "gcd_operand": k,
                })
            if d == n:
                counts["nonunit_multipliers"] += 1
                counts["multipliers_finished"] += 1
                coverage.append({"multiplier": k, "kind": "nonunit_skipped",
                                 "tested": 0, "complete": False})
                continue
            product_n = k * n
            product = 4 * product_n
            _check_deadline(deadline)
            a = isqrt(product)
            counts["isqrt_calls"] += 1
            if a * a < product:
                a += 1
            current = {
                "multiplier": k, "scale": 4, "kind": "window", "low": a,
                "requested_high": a + steps - 1, "completed_high": None,
                "next_a": a, "tested": 0, "raw_positions_covered": 0,
                "candidates_emitted": 0, "complete": False,
            }
            coverage.append(current)

            def certify_through(last):
                # Skipped residues are certified exclusions.  A survivor itself
                # enters the completed prefix only after its square/gcd checks.
                last = min(last, current["requested_high"])
                before = current["next_a"] - 1
                if last > before:
                    amount = last - before
                    counts["raw_positions_covered"] += amount
                    current["raw_positions_covered"] += amount
                    current["completed_high"] = last
                    current["next_a"] = last + 1
                    current["complete"] = current["raw_positions_covered"] == steps

            selected = CountedWindows(product_n) if use_sieve else None
            raw_block_width = 2 * shared.width if use_sieve else steps
            previous_a, discriminant = a, a * a - product
            for block_low in range(a, a + steps, raw_block_width):
                _check_deadline(deadline)
                block_high = min(current["requested_high"],
                                 block_low + raw_block_width - 1)
                if use_sieve:
                    stream = iter(windows_module.candidate_sums(
                        product_n, block_low, block_high, index=selected))
                else:
                    stream = iter(range(block_low, block_high + 1))
                while True:
                    _check_deadline(deadline)
                    counts["candidate_next_calls"] += 1
                    try:
                        candidate = next(stream)
                    except StopIteration:
                        certify_through(block_high)
                        _check_deadline(deadline)
                        break
                    counts["candidates_emitted"] += 1
                    current["candidates_emitted"] += 1
                    certify_through(candidate - 1)
                    # next() may have spent the remaining wall-clock budget in
                    # modular filtering; do not silently test one more candidate.
                    _check_deadline(deadline)
                    jump = candidate - previous_a
                    discriminant += jump * (2 * previous_a + jump)
                    previous_a = candidate
                    b = isqrt(discriminant)
                    counts["isqrt_calls"] += 1
                    counts["square_tests"] += 1
                    if b * b == discriminant:
                        counts["square_witnesses"] += 1
                        for sign in (-1, 1):
                            operand = candidate + sign * b
                            d = check(operand)
                            if _proper(n, d):
                                current["tested"] += 1
                                certify_through(candidate)
                                return finish("factor", d, {
                                    "kind": "square_difference_gcd", "multiplier": k,
                                    "scale": 4, "A": candidate, "B": b, "sign": sign,
                                    "gcd_operand": operand,
                                })
                        counts["trivial_square_witnesses"] += 1
                    current["tested"] += 1
                    certify_through(candidate)
            counts["multipliers_finished"] += 1
        return finish("multiplier_windows_exhausted")
    except _DeadlineReached:
        return finish("deadline")


def multiplied_fermat_scalar(n, count, steps, deadline=None):
    """Scalar reference: check every A in the declared scale-4 windows.

    It shares only the multiplier schedule, arithmetic verifier, and accounting
    with the sieved implementation.  No residue masks or parity assumptions are
    used; it is also the public routine's fallback for even n.
    """
    return _multiplied_fermat(n, count, steps, deadline, use_sieve=False)


def multiplied_fermat(n, count, steps, deadline=None):
    """Try ``A*A-4*k*n=B*B`` in bounded, residue-sieved multiplier windows.

    The multipliers are the first ``count`` positive squarefree integers,
    including 1.  Each window contains ``steps`` consecutive raw integer A
    positions from ceil(sqrt(4*k*n)); steps is a *span*, not a survivor count.
    First gcd(k,n) is tested.  If n=p*q and k=u*v, the intended witness is
    A=u*p+v*q, B=abs(u*p-v*q), uniformly including even multipliers.

    For odd n, the existing residues.SumWindowIndex/candidate_sums filters each
    short block before square tests.  This is safe even when k*n has more than
    two prime factors: a square witness gives integer factors (A+-B)/2 of k*n.
    Since k is squarefree, k*n is odd or has exactly one factor 2.  Its factor
    sum therefore has the required parity.  Every genuine square witness also
    survives every odd-prime discriminant mask, including primes dividing k*n.
    Even n uses the scalar fallback because that parity restriction need not hold.

    For a square witness, gcd(A-B,n) and gcd(A+B,n) are tried and trivial gcds
    rejected.  Counters distinguish raw_positions_covered, candidates_emitted,
    square_tests, sieve blocks/row selections, and all integer square roots.
    In coverage, tested counts fully checked survivors, while completed_high and
    raw_positions_covered include certified modular exclusions.  Extraction is
    blocked and checked against the deadline both before and after next().  An
    emitted but untested survivor is not included in the completed prefix.

    No completed finite window implies general factoring failure.  At most
    count*steps square tests are performed; the fixed index uses 75 short masks
    and the multiplier prefix has an explicit MAX_MULTIPLIERS setup limit.
    Preprocessing metadata describes logical cold builds, independently of the
    bounded caches' warmth.  Zero budgets build neither index.
    """
    return _multiplied_fermat(n, count, steps, deadline, use_sieve=True)
