"""Bounded, N-only proper-factor search with an exact final verifier.

The progression and sum stages reuse the published atlas sieves.  Pollard p-1,
Brent's variant of Pollard rho, and the optional Lehman and Williams p+1 stages
are classical fallback methods, not new factoring results.  An exhausted budget
means unknown, never prime or unfactorable.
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
    "lehman_multipliers": 0,
    "lehman_squares": 0,
    "pminus1_bound": 1000,
    "pplus1_bound": 0,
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


def _integer_cube_root(n):
    """Floor of the real cube root of a nonnegative integer, by integer Newton."""
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            return x
        x = y


def lehman(n, max_multipliers=0, max_squares=0):
    """Lehman's deterministic difference-of-squares search over multipliers k.

    For k = 1..max_multipliers it screens a near-sqrt window of a against
    b*b = a*a - 4*k*n; a perfect square gives a factor through gcd(a +- b, N).
    This reaches factors in roughly the middle range N**(1/3)..N**(2/3),
    including the unbalanced pairs that the Fermat prefix (too far from the
    root) and the ratio-at-most-two progression sieve both miss. A multiplier
    or square-test budget stop means unknown; it never certifies that N has no
    such factor, and a returned split is checked by exact multiplication.

    Reference: R. S. Lehman, "Factoring large integers", Math. Comp. 28 (1974).
    This is a classical bounded fallback, not a new factoring exponent.
    """
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer N >= 2")
    for key, value in (("max_multipliers", max_multipliers),
                       ("max_squares", max_squares)):
        if type(value) is not int or value < 0:
            raise ValueError(key + " must be a nonnegative integer")
    start = perf_counter()
    out = {"method": "lehman", "factors": None, "multipliers_tried": 0,
           "square_tests": 0, "window_positions": 0,
           "multiplier_limit": max_multipliers, "square_limit": max_squares,
           "sixth_root": isqrt(_integer_cube_root(n)), "reason": "multiplier_budget"}
    r6 = out["sixth_root"]
    for k in range(1, max_multipliers + 1):
        out["multipliers_tried"] += 1
        four_kn = 4 * k * n
        a = isqrt(four_kn)
        a += a * a < four_kn                 # ceil(sqrt(4kN)); delta stays >= 0
        width = r6 // (4 * isqrt(k)) + 1     # integer-safe upper bound on Lehman's window
        for _ in range(width + 1):
            if out["square_tests"] >= max_squares:
                out["reason"] = "square_budget"
                out["elapsed_seconds"] = perf_counter() - start
                return out
            delta = a * a - four_kn
            b = isqrt(delta)
            out["square_tests"] += 1
            out["window_positions"] += 1
            if b * b == delta:
                for divisor in (gcd(a + b, n), gcd(a - b, n)):
                    pair = verified_pair(n, divisor)
                    if pair:
                        out["factors"] = pair
                        out["reason"] = "found"
                        out["elapsed_seconds"] = perf_counter() - start
                        return out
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


def _lucas_v(seed, k, n):
    """V_k(seed, 1) mod n by a Montgomery ladder; V_0 = 2, V_1 = seed.

    Returns the value and the modular-multiplication count for the cost record.
    Because V_{a*b}(P,1) = V_a(V_b(P,1),1), iterating this over a prime-power
    plan with the running value as the next seed computes V_M for the product M.
    """
    if k == 0:
        return 2 % n, 0
    v0, v1 = 2 % n, seed % n
    mults = 0
    for bit in bin(k)[2:]:
        if bit == "0":
            v1 = (v0 * v1 - seed) % n
            v0 = (v0 * v0 - 2) % n
        else:
            v0 = (v0 * v1 - seed) % n
            v1 = (v1 * v1 - 2) % n
        mults += 2
    return v0, mults


def williams_pplus1(n, bound=0, seeds=(5, 7, 9)):
    """Williams' p+1 stage one over Lucas V-sequences with Q = 1.

    Shares the cached prime-power plan with Pollard p-1. Let M=lcm(1,...,bound).
    For an odd prime factor p and a seed P whose discriminant P*P-4 is a
    quadratic non-residue modulo p, a root of X*X-P*X+1 has multiplicative order
    r dividing p+1. If r divides M, then V_M(P,1) == 2 (mod p). It is sufficient
    that every prime-power component of p+1 is <= bound; merely having all its
    prime divisors <= bound is not sufficient. The relevant order can be a
    proper divisor of p+1, so p+1 dividing M is not necessary.

    A gcd exposes a proper split only when 1 < gcd(V_M-2,N) < N: collapse modulo
    every component of N instead gives gcd N. Intermediate gcds and bounded
    replay may recover a split before full saturation. Trying several seeds
    varies the discriminant and relevant order. The success regimes of p+1
    and p-1 can overlap; a prime can have both p-1 and p+1 composed of small
    prime powers. These methods offer complementary attempts, not disjoint
    classes of factorable integers.

    Reference: H. C. Williams, "A p+1 method of factoring", Math. Comp. 39
    (1982). A classical bounded fallback; an exhausted bound means unknown, and
    any split is checked by exact multiplication.
    """
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer N >= 2")
    if type(bound) is not int or bound < 0:
        raise ValueError("bound must be a nonnegative integer")
    seeds = tuple(seeds)
    if any(type(seed) is not int or seed < 3 for seed in seeds):
        raise ValueError("p+1 seeds must be integers >= 3")
    start = perf_counter()
    before = _prime_power_plan.cache_info().misses
    plan = _prime_power_plan(bound)
    setup = perf_counter() - start
    out = {"method": "williams_pplus1", "factors": None, "bound": bound,
           "seeds": list(seeds), "seeds_tried": 0, "lucas_calls": 0,
           "gcd_calls": 0, "ladder_multiplications": 0,
           "plan_entries": len(plan),
           "plan_cold": _prime_power_plan.cache_info().misses > before,
           "plan_seconds": setup}
    for seed in seeds if plan else ():
        out["seeds_tried"] += 1
        x = seed % n
        for prime, exponent in plan:
            previous = x
            x, mults = _lucas_v(x, exponent, n)
            out["lucas_calls"] += 1
            out["ladder_multiplications"] += mults
            d = gcd(x - 2, n)
            out["gcd_calls"] += 1
            pair = verified_pair(n, d)
            if pair:
                out["factors"] = pair
                break
            if d == n:
                # One prime power collapsed both orders at once. Replay that
                # power one prime at a time, inside the same finite plan.
                x, remaining = previous, exponent
                while remaining > 1:
                    x, mults = _lucas_v(x, prime, n)
                    remaining //= prime
                    out["lucas_calls"] += 1
                    out["ladder_multiplications"] += mults
                    d = gcd(x - 2, n)
                    out["gcd_calls"] += 1
                    pair = verified_pair(n, d)
                    if pair:
                        out["factors"] = pair
                        break
                    if d == n:
                        break
                break  # saturated seed; a fresh seed may have a usable discriminant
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
    "model": "CPython arbitrary-precision integers; b=bit_length(N), schoolbook bit upper bounds. F Fermat positions, L Lehman multipliers with W total window positions, R rho evaluations, B p-1/p+1 bound, A=2 bases, G p+1 seeds; fixed atlas charts. Existing diagnostic profile costs are separate.",
    "T_build": "reuse atlas progression/sum indices, plus O(B log(B+2) loglog(B+3)) conservative bit work for the cached prime-power plan shared by the p-1 and p+1 stages",
    "T_setup": "public arithmetic and heuristic equal-factor-bit bounds O(b^2 log(b+2)); the integer sixth root for Lehman's window is O(b^2); progression and sum stage setup charged in their own records",
    "T_online": "F*O(b^2 log(b+2)) for Fermat; progression and sum costs in their records; Lehman O((L+W)*b^2) for the per-multiplier square tests, W the total screened window positions; p-1 O(A*B*log(B+2)*b^2) conservative, including saturation replay; p+1 O(G*B*log(B+2)*b^2) conservative over the shared plan via Lucas ladders, including replay; rho O((1+R)*b^2) for polynomial/product steps and gcds",
    "T_verify": "O(b^2) exact division and multiplication for each proposed proper split; no primality proof is claimed",
    "S_index": "fixed atlas indices plus at most four cached O(Bmax log(Bmax+2))-bit prime-power plans, Bmax the largest retained bound, shared by the p-1 and p+1 stages",
    "S_peak": "shared indices plus bounded progression survivors, one sum mask, O(b) Lucas/Lehman workspace, O(B log(B+2)+b) bits for classical stages; diagnostic catalogue excluded",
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

    if config["lehman_multipliers"] and config["lehman_squares"]:
        stage = lehman(n, config["lehman_multipliers"], config["lehman_squares"])
        out["stages"].append(stage)
        if stage["factors"]:
            return finish(stage["factors"], stage["method"])

    if config["pminus1_bound"] >= 2:
        stage = pollard_pminus1(n, config["pminus1_bound"])
        out["stages"].append(stage)
        if stage["factors"]:
            return finish(stage["factors"], stage["method"])

    if config["pplus1_bound"] >= 2:
        stage = williams_pplus1(n, config["pplus1_bound"])
        out["stages"].append(stage)
        if stage["factors"]:
            return finish(stage["factors"], stage["method"])

    if config["rho_steps"] and config["rho_restarts"]:
        stage = brent_rho(n, config["rho_steps"], config["rho_restarts"])
        out["stages"].append(stage)
        if stage["factors"]:
            return finish(stage["factors"], stage["method"])
    return finish(None, None)
