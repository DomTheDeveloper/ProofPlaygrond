"""Bounded, N-only proper-factor search with an exact final verifier.

The progression and sum stages reuse the published atlas sieves.  Pollard p-1
and Brent's variant of Pollard rho are classical fallback methods, not new
factoring results.  An exhausted budget means unknown, never prime or unfactorable.
"""
from functools import lru_cache
from math import gcd, isqrt
from random import Random
from time import perf_counter


DEFAULT_OPTIONS = {
    "fermat_steps": 16,
    "progression_blocks": 256,
    "progression_squares": 16,
    "sum_blocks": 64,
    "sum_candidates": 256,
    "pminus1_bound": 1000,
    "rho_steps": 50000,
    "rho_restarts": 4,
}


def validate_options(options=None):
    selected = dict(DEFAULT_OPTIONS)
    if options is not None:
        unknown = set(options) - selected.keys()
        if unknown:
            raise ValueError("unknown factor option(s): " + ", ".join(sorted(unknown)))
        selected.update(options)
    for key, value in selected.items():
        if type(value) is not int or value < 0:
            raise ValueError(key + " must be a nonnegative integer")
    return selected


def verified_pair(n, divisor):
    """Return a proper integer split; no primality assertion is made."""
    if type(divisor) is not int or not 1 < divisor < n:
        return None
    cofactor, remainder = divmod(n, divisor)
    if remainder or cofactor <= 1 or divisor * cofactor != n:
        return None
    return tuple(sorted((divisor, cofactor)))


def fermat_prefix(n, steps=16):
    """A short unfiltered prefix avoids paying a sieve setup for close factors."""
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer N >= 2")
    if type(steps) is not int or steps < 0:
        raise ValueError("steps must be a nonnegative integer")
    start = perf_counter()
    a = isqrt(n)
    a += a * a < n
    delta = a * a - n
    out = {"method": "fermat_prefix", "factors": None, "steps": 0,
           "square_tests": 0, "limit": steps}
    for _ in range(steps):
        d = isqrt(delta)
        out["steps"] += 1
        out["square_tests"] += 1
        if d * d == delta:
            pair = verified_pair(n, a - d)
            if pair:
                out["factors"] = pair
                break
        delta += 2 * a + 1
        a += 1
    out["elapsed_seconds"] = perf_counter() - start
    return out


@lru_cache(maxsize=4)
def _prime_power_plan(bound):
    if bound < 2:
        return ()
    flags = bytearray(b"\x01") * (bound + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((bound - p*p) // p + 1)
    powers = []
    for p in range(2, bound + 1):
        if flags[p]:
            exponent = p
            while exponent <= bound // p:
                exponent *= p
            powers.append((p, exponent))
    return tuple(powers)


def pollard_pminus1(n, bound=1000, bases=(2, 3)):
    """Stage one with intermediate gcds and prime-power saturation recovery."""
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer N >= 2")
    if type(bound) is not int or bound < 0:
        raise ValueError("bound must be a nonnegative integer")
    bases = tuple(bases)
    if any(type(base) is not int or base < 2 for base in bases):
        raise ValueError("p-1 bases must be integers >= 2")
    start = perf_counter()
    before = _prime_power_plan.cache_info().misses
    plan = _prime_power_plan(bound)
    setup = perf_counter() - start
    out = {"method": "pollard_pminus1", "factors": None, "bound": bound,
           "bases": list(bases), "bases_tried": 0, "pow_calls": 0,
           "gcd_calls": 0, "power_exponent_bits": 0,
           "plan_entries": len(plan), "plan_cold": _prime_power_plan.cache_info().misses > before,
           "plan_seconds": setup}
    for base in bases if plan else ():
        out["bases_tried"] += 1
        a = base % n
        out["gcd_calls"] += 1
        pair = verified_pair(n, gcd(a, n))
        if pair:
            out["factors"] = pair
            break
        for prime, exponent in plan:
            previous = a
            a = pow(a, exponent, n)
            out["pow_calls"] += 1
            out["power_exponent_bits"] += exponent.bit_length()
            d = gcd(a - 1, n)
            out["gcd_calls"] += 1
            pair = verified_pair(n, d)
            if pair:
                out["factors"] = pair
                break
            if d == n:
                # Both prime orders may have collapsed in one large prime power.
                # Replay that power one prime at a time, within the same finite plan.
                a, remaining = previous, exponent
                while remaining > 1:
                    a = pow(a, prime, n)
                    remaining //= prime
                    out["pow_calls"] += 1
                    out["power_exponent_bits"] += prime.bit_length()
                    d = gcd(a - 1, n)
                    out["gcd_calls"] += 1
                    pair = verified_pair(n, d)
                    if pair:
                        out["factors"] = pair
                        break
                    if d == n:
                        break
                break  # saturated base; a fresh base may have a different order
        if out["factors"]:
            break
    out["elapsed_seconds"] = perf_counter() - start
    return out


def brent_rho(n, max_steps=50000, max_restarts=4, batch_size=64):
    """Reproducible Brent rho; ALL polynomial evaluations share max_steps.

    Restart quotas prevent the first unlucky walk consuming every restart.
    Batched gcd saturation is replayed individually and charged to the same cap.
    """
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer N >= 2")
    for key, value in (("max_steps", max_steps), ("max_restarts", max_restarts)):
        if type(value) is not int or value < 0:
            raise ValueError(key + " must be a nonnegative integer")
    if type(batch_size) is not int or batch_size < 1:
        raise ValueError("batch_size must be positive")
    start = perf_counter()
    out = {"method": "brent_rho", "factors": None, "steps": 0,
           "product_multiplications": 0, "gcd_calls": 0, "restarts": 0,
           "step_limit": max_steps, "restart_limit": max_restarts,
           "batch_size": batch_size, "seed_rule": "Python Random(N xor 0x5A17)"}
    rng = Random(n ^ 0x5A17)
    for attempt in range(max_restarts):
        available = max_steps - out["steps"]
        if not available:
            break
        quota = (available + max_restarts - attempt - 1) // (max_restarts - attempt)
        end = out["steps"] + quota
        out["restarts"] += 1
        y = rng.randrange(1, n)
        c = rng.randrange(1, n)
        r, d = 1, 1
        while d == 1 and out["steps"] < end:
            x = y
            for _ in range(min(r, end - out["steps"])):
                y = (y * y + c) % n
                out["steps"] += 1
            if out["steps"] >= end:
                break
            k = 0
            while k < r and d == 1 and out["steps"] < end:
                ys = y
                product = 1
                count = min(batch_size, r - k, end - out["steps"])
                for _ in range(count):
                    y = (y * y + c) % n
                    product = product * abs(x - y) % n
                    out["steps"] += 1
                    out["product_multiplications"] += 1
                d = gcd(product, n)
                out["gcd_calls"] += 1
                k += count
                if d == n:
                    # Replay only this batch. A restart follows if it saturates again.
                    d = 1
                    for _ in range(min(count, end - out["steps"])):
                        ys = (ys * ys + c) % n
                        out["steps"] += 1
                        d = gcd(abs(x - ys), n)
                        out["gcd_calls"] += 1
                        if d > 1:
                            break
                    if d == 1:
                        d = n
            r *= 2
        pair = verified_pair(n, d)
        if pair:
            out["factors"] = pair
            break
    out["elapsed_seconds"] = perf_counter() - start
    return out


COSTS = {
    "model": "CPython arbitrary-precision integers; b=bit_length(N), schoolbook bit upper bounds. F Fermat positions, R rho evaluations, B p-1 bound, A=2 bases; fixed atlas charts. Existing diagnostic profile costs are separate.",
    "T_build": "reuse atlas progression/sum indices, plus O(B log(B+2) loglog(B+3)) conservative bit work for the cached p-1 sieve and prime-power plan",
    "T_setup": "public arithmetic and heuristic equal-factor-bit bounds O(b^2 log(b+2)); progression and sum stage setup charged in their own records",
    "T_online": "F*O(b^2 log(b+2)) for Fermat; progression and sum costs in their records; p-1 O(A*B*log(B+2)*b^2) conservative, including saturation replay; rho O((1+R)*b^2) for polynomial/product steps and gcds",
    "T_verify": "O(b^2) exact division and multiplication for each proposed proper split; no primality proof is claimed",
    "S_index": "fixed atlas indices plus at most four cached O(Bmax log(Bmax+2))-bit p-1 plans, Bmax the largest retained bound",
    "S_peak": "shared indices plus bounded progression survivors, one sum mask, O(B log(B+2)+b) bits for classical stages; diagnostic catalogue excluded",
}


def factor_integer(n, *, options=None, known_divisors=(), known_pairs=(),
                   sum_bounds=None, factor_bounds=None, progression_done=False):
    """Find one verified proper split. Heuristic bounds never certify absence."""
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer N >= 2")
    config = validate_options(options)
    start = perf_counter()
    out = {"status": "unknown", "factors": None, "method": None,
           "verified": False, "primality_proven": False,
           "reason": "bounded portfolio exhausted without a proper split",
           "options": config, "stages": [], "costs": dict(COSTS)}

    def finish(pair, method):
        if pair is not None:
            checked = verified_pair(n, pair[0])
            if checked is None or checked != tuple(sorted(pair)):
                raise ArithmeticError("factor backend returned an invalid split")
            out.update(status="factored", factors=checked, method=method,
                       verified=True, reason="proper integer factors multiply exactly to N")
        out["elapsed_seconds"] = perf_counter() - start
        return out

    for method, pair in known_pairs:
        if pair:
            return finish(pair, method)
    for divisor in known_divisors:
        pair = verified_pair(n, divisor)
        if pair:
            return finish(pair, "existing_small_divisor")
    if n % 2 == 0 and n > 2:
        return finish((2, n // 2), "even")
    root = isqrt(n)
    if root * root == n and root > 1:
        return finish((root, root), "perfect_square")
    # Standalone use also gets the atlas's small-prime coverage.
    for divisor in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
                    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103,
                    107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
                    163, 167, 173, 179, 181, 191, 193, 197, 199):
        if n % divisor == 0:
            pair = verified_pair(n, divisor)
            if pair:
                return finish(pair, "small_divisor")

    if config["fermat_steps"]:
        stage = fermat_prefix(n, config["fermat_steps"])
        out["stages"].append(stage)
        if stage["factors"]:
            return finish(stage["factors"], stage["method"])

    if not progression_done and config["progression_blocks"]:
        from progression_fibers import search_progressions
        k = (n.bit_length() + 1) // 2
        domains = [(factor_bounds, "caller")] if factor_bounds else [
            ((max(2, 1 << (k - 1)), (1 << k) - 1),
             "equal factor bit lengths, inferred as a search heuristic from N"),
            ((max(2, isqrt(n//2)), isqrt(2*n)),
             "factor ratio at most two, used as an N-only search heuristic"),
        ]
        blocks_left, squares_left = config["progression_blocks"], config["progression_squares"]
        for bounds, source in domains:
            if bounds[0] >= bounds[1] or not blocks_left:
                continue
            t = perf_counter()
            stage = search_progressions(n, *bounds, max_blocks=blocks_left,
                                        max_squares=squares_left)
            stage.update(method="progression", bounds=list(bounds),
                         bounds_source=source, complete_factor_domain=False,
                         global_blocks_remaining_before=blocks_left,
                         global_squares_remaining_before=squares_left,
                         elapsed_seconds=perf_counter() - t)
            blocks_left -= stage["blocks"]
            squares_left -= stage["square_tests"]
            out["stages"].append(stage)
            if stage["pair"]:
                return finish(stage["pair"], "progression")

    if config["sum_blocks"] and config["sum_candidates"]:
        from missing_sum import search_missing_sum
        stage = search_missing_sum(n, sum_bounds=sum_bounds,
                                   max_blocks=config["sum_blocks"],
                                   max_candidates=config["sum_candidates"])
        stage["method"] = "missing_sum"
        out["stages"].append(stage)
        if stage["factors"]:
            return finish(stage["factors"], "missing_sum")

    if config["pminus1_bound"] >= 2:
        stage = pollard_pminus1(n, config["pminus1_bound"])
        out["stages"].append(stage)
        if stage["factors"]:
            return finish(stage["factors"], stage["method"])

    if config["rho_steps"] and config["rho_restarts"]:
        stage = brent_rho(n, config["rho_steps"], config["rho_restarts"])
        out["stages"].append(stage)
        if stage["factors"]:
            return finish(stage["factors"], stage["method"])
    return finish(None, None)
