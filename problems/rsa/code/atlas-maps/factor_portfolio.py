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
    "fermat_wheel_candidates": 0,  # from-N QR-wheel Fermat midpoint scan (0=off); strong on
    "progression_blocks": 256,
    "progression_squares": 16,
    "sum_blocks": 64,
    "sum_candidates": 256,
    "lehman_multipliers": 0,
    "lehman_squares": 0,
    "dyadic_rounds": 32,    # 2-adic midpoint probe: cap on the 2-adic exponent t (0=off)
    "dyadic_blocks": 256,   # 2-adic midpoint probe: walk length per square-root class
    "pminus1_bound": 1000,
    "pplus1_bound": 0,
    "rho_steps": 50000,
    "rho_restarts": 4,
    # Complementary stages added later (0 disables a stage):
    "pminus1_b2": 0,        # p-1 stage-two bound; stage one only when <= pminus1_bound
    "pplus1_b2": 0,         # Williams p+1 stage-two bound (reserved; their p+1 is stage-one)
    "ecm_curves": 30,       # Lenstra ECM curves; the main medium-factor addition
    "ecm_b1": 11000,        # ECM stage-one smoothness bound
    "ecm_b2": 0,            # ECM stage-two bound; stage one only when 0
    "ecm_ladder_digits": 0, # GMP-ECM optimal B1 escalation up to this factor-digit level (0=off)
    "qs_max_bits": 0,       # quadratic-sieve backend when 2 < bit_length(N) <= this
}


# A maximum-effort bounded preset for solve(..., factor_strength="strong"). It is
# still bounded and still abstains on a balanced RSA modulus; it does not add a
# number-field sieve. It simply spends far more of every stage before giving up.
STRONG_OPTIONS = {
    "fermat_steps": 200,
    "fermat_wheel_candidates": 20_000_000,
    "progression_blocks": 4096,
    "progression_squares": 256,
    "sum_blocks": 1024,
    "sum_candidates": 4096,
    "dyadic_rounds": 96,
    "dyadic_blocks": 4096,
    "pminus1_bound": 100_000,
    "pminus1_b2": 2_000_000,
    "pplus1_bound": 50_000,
    "pplus1_b2": 1_000_000,
    "rho_steps": 2_000_000,
    "rho_restarts": 8,
    "ecm_curves": 400,
    "ecm_b1": 50_000,
    "ecm_b2": 5_000_000,
    "ecm_ladder_digits": 25,
    "qs_max_bits": 160,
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


# --------------------------------------------------------------------------- #
# Complementary classical stages added on top of the original portfolio:
# Williams p+1, a p-1 stage two, Lenstra ECM, and a quadratic-sieve backend.
# Each returns the same stage dict shape and splits are checked by verified_pair.
# --------------------------------------------------------------------------- #

@lru_cache(maxsize=8)
def _primes_in(low, high):
    """Primes in the half-open interval (low, high]."""
    if high < 2 or high <= low:
        return ()
    flags = bytearray(b"\x01") * (high + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(high) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((high - p*p) // p + 1)
    return tuple(p for p in range(low + 1, high + 1) if flags[p])


def pollard_pminus1_stage_two(n, b1, b2, base=2):
    """Stage two for p-1: one remaining prime in (b1, b2] after a b1-smooth stage one."""
    if type(n) is not int or n < 2 or b2 <= b1:
        return {"method": "pollard_pminus1_stage2", "factors": None, "b1": b1, "b2": b2,
                "pow_calls": 0, "gcd_calls": 0, "elapsed_seconds": 0.0}
    start = perf_counter()
    out = {"method": "pollard_pminus1_stage2", "factors": None, "b1": b1, "b2": b2,
           "pow_calls": 0, "gcd_calls": 0}
    a = base % n
    for prime, exponent in _prime_power_plan(b1):
        a = pow(a, exponent, n)
        out["pow_calls"] += 1
    d = gcd(a - 1, n)
    out["gcd_calls"] += 1
    pair = verified_pair(n, d)
    if pair is None and d != n:
        primes = _primes_in(b1, b2)
        if primes:
            a_powers = {}
            last = pow(a, primes[0], n)
            out["pow_calls"] += 1
            acc = (last - 1) % n
            prev = primes[0]
            for q in primes[1:]:
                gap = q - prev
                step = a_powers.get(gap)
                if step is None:
                    step = a_powers[gap] = pow(a, gap, n)
                    out["pow_calls"] += 1
                last = last * step % n
                acc = acc * (last - 1) % n
                prev = q
            d = gcd(acc, n)
            out["gcd_calls"] += 1
            pair = verified_pair(n, d)
    out["factors"] = pair
    out["elapsed_seconds"] = perf_counter() - start
    return out


# ---- Lenstra ECM on Montgomery curves (Suyama parametrization, two stages) ---- #

def _mont_double(P, a24, n):
    X, Z = P
    t = (X + Z) % n
    u = (X - Z) % n
    t2 = t * t % n
    u2 = u * u % n
    diff = (t2 - u2) % n
    return t2 * u2 % n, diff * (u2 + a24 * diff) % n


def _mont_add(P, Q, D, n):
    Xp, Zp = P
    Xq, Zq = Q
    Xd, Zd = D
    t = (Xp - Zp) * (Xq + Zq) % n
    u = (Xp + Zp) * (Xq - Zq) % n
    return Zd * (t + u) ** 2 % n, Xd * (t - u) ** 2 % n


def _mont_ladder(k, P, a24, n):
    if k == 0:
        return (0, 0)
    if k == 1:
        return P
    R0, R1 = P, _mont_double(P, a24, n)
    for bit in bin(k)[3:]:
        if bit == "0":
            R1 = _mont_add(R0, R1, P, n)
            R0 = _mont_double(R0, a24, n)
        else:
            R0 = _mont_add(R0, R1, P, n)
            R1 = _mont_double(R1, a24, n)
    return R0


def _ecm_one_curve(n, b1, b2, sigma, primes):
    """One Suyama curve; returns a divisor or None. Division failures leak a factor."""
    try:
        u = (sigma * sigma - 5) % n
        v = (4 * sigma) % n
        X, Z = pow(u, 3, n), pow(v, 3, n)
        num = (v - u) ** 3 * (3 * u + v) % n
        den = 4 * pow(u, 3, n) * v % n
        g = gcd(den, n)
        if 1 < g < n:
            return g
        a24 = num * pow(den, -1, n) % n
    except ValueError:
        return None
    P = (X % n, Z % n)
    for p in primes:
        if p > b1:
            break
        pe = p
        while pe * p <= b1:
            pe *= p
        P = _mont_ladder(pe, P, a24, n)
    g = gcd(P[1], n)
    if 1 < g < n:
        return g
    if g == n or b2 <= b1:
        return None
    # Stage 2: write each prime q in (b1, b2] as m*D + e, |e| <= D/2, then
    # q*P = O (mod factor) iff x(m*D*P) == x(|e|*P); accumulate and take one gcd.
    D = max(2, isqrt(b2))
    half = D // 2 + 1
    baby = [None] * (half + 1)
    baby[1] = P
    cur = _mont_double(P, a24, n)
    if half >= 2:
        baby[2] = cur
    prev = P
    for j in range(3, half + 1):
        cur, prev = _mont_add(cur, P, prev, n), cur
        baby[j] = cur
    DP = _mont_ladder(D, P, a24, n)
    giants = {}
    acc = 1
    for q in _primes_in(b1, b2):
        m = (q + D // 2) // D
        e = q - m * D
        if m not in giants:
            giants[m] = _mont_ladder(m, DP, a24, n)
        Xg, Zg = giants[m]
        if e == 0:
            acc = acc * Zg % n
        else:
            Xj, Zj = baby[abs(e)]
            acc = acc * ((Xg * Zj - Xj * Zg) % n) % n
        if acc == 0:
            break
    g = gcd(acc, n)
    return g if 1 < g < n else None


def lenstra_ecm(n, b1=11000, b2=0, curves=40, *, time_limit=None, seed=None):
    """Lenstra ECM. Tries up to `curves` Suyama curves; expected time is governed by
    the smaller factor, not by log N, so a balanced RSA modulus stays out of reach."""
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer N >= 2")
    for key, value in (("b1", b1), ("b2", b2), ("curves", curves)):
        if type(value) is not int or value < 0:
            raise ValueError(key + " must be a nonnegative integer")
    start = perf_counter()
    out = {"method": "lenstra_ecm", "factors": None, "b1": b1, "b2": b2 or b1,
           "curves": curves, "curves_tried": 0, "seed_rule": "Python Random(N xor 0xEC5A)"}
    if b2 and b2 < b1:
        raise ValueError("b2 must be 0 or at least b1")
    stage_b2 = b2 if b2 else b1
    # ECM needs an odd composite large enough to draw a Suyama sigma; otherwise abstain.
    if n % 2 == 0:
        out["factors"] = verified_pair(n, 2)
        out["elapsed_seconds"] = perf_counter() - start
        return out
    if n < 9 or is_probable_prime(n):
        out["elapsed_seconds"] = perf_counter() - start
        return out
    rng = Random(n ^ 0xEC5A) if seed is None else Random(seed)
    primes = _prime_power_plan(b1)  # reuse the sieve; we only need the primes
    primes = tuple(p for p, _ in primes)
    for _ in range(curves):
        if time_limit is not None and perf_counter() - start > time_limit:
            break
        out["curves_tried"] += 1
        sigma = rng.randrange(6, n - 1)
        d = _ecm_one_curve(n, b1, stage_b2, sigma, primes)
        pair = verified_pair(n, d) if d else None
        if pair:
            out["factors"] = pair
            break
    out["elapsed_seconds"] = perf_counter() - start
    return out


def quadratic_sieve_stage(n, max_bits=0):
    """Call the repository classroom quadratic sieve (code/tooth-midpoint) when
    2 < bit_length(N) <= max_bits and NumPy is importable. A general balanced
    backend; off unless max_bits is set. Returns a stage dict (factors or None)."""
    start = perf_counter()
    out = {"method": "quadratic_sieve", "factors": None, "max_bits": max_bits,
           "attempted": False}
    if max_bits and 2 < n.bit_length() <= max_bits and n % 2:
        out["attempted"] = True
        try:
            import os
            import sys
            qs_dir = os.path.normpath(os.path.join(
                os.path.dirname(os.path.abspath(__file__)), "..", "tooth-midpoint"))
            if qs_dir not in sys.path:
                sys.path.insert(0, qs_dir)
            import quadratic_sieve as qs
            g = qs.factor(n)[0]
            out["factors"] = verified_pair(n, g)
        except Exception as exc:
            out["error"] = type(exc).__name__
    out["elapsed_seconds"] = perf_counter() - start
    return out


# ---- primality (Baillie-PSW) and perfect power, for labelling and the weak scan ---- #

_MR_SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def _mr(n, a):
    d, s = n - 1, 0
    while not d & 1:
        d >>= 1
        s += 1
    x = pow(a, d, n)
    if x == 1 or x == n - 1:
        return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False


def _jacobi(a, m):
    a %= m
    r = 1
    while a:
        while not a & 1:
            a >>= 1
            if m & 7 in (3, 5):
                r = -r
        a, m = m, a
        if a & 3 == 3 and m & 3 == 3:
            r = -r
        a %= m
    return r if m == 1 else 0


def _strong_lucas(n):
    D, sign = 5, 1
    while _jacobi(D * sign, n) != -1:
        sign, D = -sign, D + 2
        if D > 80 and isqrt(n) ** 2 == n:
            return False
    Dv = D * sign
    P, Q = 1, (1 - Dv) // 4
    d, s = n + 1, 0
    while not d & 1:
        d >>= 1
        s += 1
    U, V, Qk = 0, 2, 1
    inv2 = (n + 1) >> 1
    for bit in bin(d)[2:]:
        U, V = U * V % n, (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if bit == "1":
            U, V = ((P * U + V) * inv2) % n, ((Dv * U + P * V) * inv2) % n
            Qk = Qk * Q % n
    if U == 0 or V == 0:
        return True
    for _ in range(s - 1):
        V = (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if V == 0:
            return True
    return False


def is_probable_prime(n):
    """Deterministic Miller-Rabin below 3.3e24, Baillie-PSW above (no known counterexample)."""
    n = int(n)
    if n < 2:
        return False
    for p in _MR_SMALL:
        if n % p == 0:
            return n == p
    if n < 3_317_044_064_679_887_385_961_981:
        return all(_mr(n, a) for a in _MR_SMALL if a < n)
    return _mr(n, 2) and _strong_lucas(n)


def perfect_power(n):
    """Primitive (base, exponent) with base**exponent == n, exponent >= 2, else None."""
    n = int(n)
    if n < 4:
        return None
    for k in range(n.bit_length(), 1, -1):
        lo, hi = 1, 1 << (n.bit_length() // k + 1)
        while lo < hi:
            mid = (lo + hi) // 2
            if mid ** k < n:
                lo = mid + 1
            else:
                hi = mid
        if lo >= 2 and lo ** k == n:
            return lo, k
    return None


def weakness_scan(n, *, trial_bound=1_000_000, fermat_steps=200_000,
                  pminus1_bound=50_000, pplus1_bound=20_000, ecm_b1=2_000, ecm_curves=24):
    """Weak indicator: fast red flags a securely generated RSA modulus does not have.
    A clean scan is evidence of absence of *these* weaknesses only, not of security."""
    n = int(n)
    start = perf_counter()
    findings = []

    def flag(weakness, detail, divisor=None):
        rec = {"weakness": weakness, "detail": detail}
        pair = verified_pair(n, divisor) if divisor else None
        if pair:
            rec["factor"] = pair[0]
            rec["factor_bits"] = pair[0].bit_length()
        findings.append(rec)

    if n < 2:
        return {"appears_weak": False, "findings": [], "seconds": 0.0}
    if n % 2 == 0:
        flag("even_modulus", "N is even", 2)
    if is_probable_prime(n):
        return {"appears_weak": True, "seconds": round(perf_counter() - start, 6),
                "findings": [{"weakness": "not_a_semiprime", "detail": "N is prime"}]}
    pp = perfect_power(n)
    if pp:
        flag("perfect_power", f"N = {pp[0]}^{pp[1]} (repeated factor, not two distinct primes)", pp[0])
    for p in _prime_sieve_list(trial_bound):
        if p * p > n:
            break
        if n % p == 0:
            flag("small_prime_factor", f"a prime factor <= {trial_bound} divides N", p)
            break
    fp = fermat_prefix(n, max(1, fermat_steps // 1))
    if fp["factors"]:
        flag("close_prime_factors", "Fermat split N within the step budget; |p-q| is tiny", fp["factors"][0])
    if not any("factor" in f for f in findings):
        r = brent_rho(n, 1 << 18, 2)
        if r["factors"]:
            flag("medium_factor_rho", "Pollard rho split N quickly; a factor far below sqrt(N)", r["factors"][0])
        pm = pollard_pminus1(n, pminus1_bound)
        if pm["factors"]:
            flag("smooth_p_minus_1", f"a prime factor has p-1 that is ~{pminus1_bound}-smooth", pm["factors"][0])
        pp1 = williams_pplus1(n, pplus1_bound, seeds=(5, 8))
        if pp1["factors"]:
            flag("smooth_p_plus_1", f"a prime factor has p+1 that is ~{pplus1_bound}-smooth", pp1["factors"][0])
        if not any("factor" in f for f in findings):
            ec = lenstra_ecm(n, ecm_b1, ecm_b1 * 50, ecm_curves)
            if ec["factors"]:
                flag("ecm_smooth_curve_order", f"a short ECM run (B1={ecm_b1}) split N; a small or smooth factor", ec["factors"][0])
    return {"appears_weak": bool(findings), "findings": findings,
            "recovered_factor_bits": min((f["factor_bits"] for f in findings if "factor_bits" in f), default=None),
            "seconds": round(perf_counter() - start, 6)}


@lru_cache(maxsize=4)
def _prime_sieve_list(limit):
    if limit < 2:
        return ()
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return tuple(i for i in range(limit + 1) if flags[i])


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

    if config["fermat_wheel_candidates"] >= 2:
        # From-N QR-sieve wheel on Fermat midpoints (constant-floors Section 5): test
        # m^2-N for a square only on midpoints that survive the quadratic-residue wheel
        # mod 720720. Measured ~250x fewer square tests, ~30x faster than an unfiltered
        # scan over the same window. A candidate-count reduction, still exponential.
        from fermat_wheel import wheeled_fermat
        t = perf_counter()
        pair, wstats = wheeled_fermat(n, config["fermat_wheel_candidates"])
        wstats["elapsed_seconds"] = perf_counter() - t
        out["stages"].append(wstats)
        if pair:
            return finish(pair, "wheeled_fermat")

    if config["dyadic_rounds"]:
        # 2-adic square-root-class midpoint (Steinfeld-Zheng / Hittmeir): jumps to the
        # O(bits) residue classes where the half-gap has a small odd part. Exact; a
        # strict generalization of Fermat. Lean: factor-midpoint-search.
        from dyadic_midpoint import dyadic_midpoint_factor
        t = perf_counter()
        pair = dyadic_midpoint_factor(n, rounds=config["dyadic_rounds"],
                                      blocks=config["dyadic_blocks"] or 256)
        out["stages"].append({"method": "dyadic_midpoint", "factors": pair,
                              "rounds": config["dyadic_rounds"],
                              "blocks": config["dyadic_blocks"] or 256,
                              "elapsed_seconds": perf_counter() - t})
        if pair:
            return finish(pair, "dyadic_midpoint")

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
        if config["pminus1_b2"] > config["pminus1_bound"]:
            stage = pollard_pminus1_stage_two(n, config["pminus1_bound"], config["pminus1_b2"])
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

    if config["ecm_curves"] and config["ecm_b1"] >= 2:
        stage = lenstra_ecm(n, config["ecm_b1"], config["ecm_b2"], config["ecm_curves"])
        out["stages"].append(stage)
        if stage["factors"]:
            return finish(stage["factors"], stage["method"])

    if config["ecm_ladder_digits"] >= 20:
        # GMP-ECM optimal B1 escalation: pretest by target factor size (ecm_schedule).
        from ecm_schedule import ecm_escalate
        d, rep = ecm_escalate(n, max_digits=config["ecm_ladder_digits"])
        rep["method"] = "ecm_escalate"
        out["stages"].append(rep)
        pair = verified_pair(n, d) if d else None
        if pair:
            return finish(pair, "ecm_escalate")

    if config["qs_max_bits"] >= 4:
        stage = quadratic_sieve_stage(n, config["qs_max_bits"])
        out["stages"].append(stage)
        if stage["factors"]:
            return finish(stage["factors"], stage["method"])
    return finish(None, None)
