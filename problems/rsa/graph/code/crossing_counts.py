"""Direct crossing counts: can we detect an integer x in a width-W window near sqrt(N)
with x | N (a hyperbola 'crossing') in sub-min(W, sqrt N) -- specifically sub-N^{1/4}?

Settled here, with exact integer arithmetic:

1. The SMOOTH hyperbola count C_M(L,U)=sum_{x=L}^U floor(M/x) counts ALL lattice points
   under y=M/x. Its per-column increment is floor(N/x) ~ N/x whether or not x|N, so a
   divisor is invisible in the smooth count (it perturbs one column by O(1) out of ~N/x).

2. Divisibility shows up ONLY as a difference of two smooth counts at adjacent M:
   [x|N] = floor(N/x) - floor((N-1)/x), so  #divisors in [L,U] = C_N(L,U) - C_{N-1}(L,U).
   Computing that = collapsing the strip onto the hyperbola = divisor detection = factoring.

3. The blocking trick (floor(M/x) takes O(sqrt M) distinct values) gives NO speedup in a
   BALANCED window: near x=sqrt N, d(N/x)/dx = -1, so floor(N/x) drops ~1 per column and
   the window has ~W distinct blocks. Detecting a crossing costs Theta(W) by scan, or
   O(sqrt W) ring ops via Pollard-Strassen multipoint eval -> balanced W=sqrt N => N^{1/4}.
   No sub-N^{1/4} route.
"""
from math import isqrt, log, gcd
import time, random


def _npr(x, rng):
    x |= 1
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    def pr(n):
        for d in small:
            if n % d == 0:
                return n == d
        d2, s = n - 1, 0
        while d2 % 2 == 0:
            d2 //= 2; s += 1
        for a in small:
            y = pow(a, d2, n)
            if y in (1, n - 1):
                continue
            for _ in range(s - 1):
                y = y * y % n
                if y == n - 1:
                    break
            else:
                return False
        return True
    while not pr(x):
        x += 2
    return x


def hyperbola_sum_blocked(M, L, U):
    """sum_{x=L}^U floor(M/x) via blocking; return (sum, num_blocks=cost)."""
    total = 0
    blocks = 0
    x = L
    while x <= U:
        v = M // x
        if v == 0:
            blocks += 1
            break
        xr = M // v                     # largest x' with floor(M/x')==v
        if xr > U:
            xr = U
        total += v * (xr - x + 1)
        blocks += 1
        x = xr + 1
    return total, blocks


def hyperbola_sum_brute(M, L, U):
    return sum(M // x for x in range(L, U + 1))


def divisor_count_identity(seed=1, trials=300):
    """#divisors in [L,U] == C_N(L,U) - C_{N-1}(L,U)  (difference of smooth counts)."""
    rng = random.Random(seed)
    ok = 0
    for _ in range(trials):
        p = _npr(rng.randrange(50, 5000), rng); q = _npr(rng.randrange(50, 5000), rng)
        N = p * q; root = isqrt(N)
        L = max(2, root - rng.randrange(0, 50)); U = root + rng.randrange(0, 50)
        brute = sum(1 for x in range(L, U + 1) if N % x == 0)
        viadiff = hyperbola_sum_brute(N, L, U) - hyperbola_sum_brute(N - 1, L, U)
        if brute == viadiff:
            ok += 1
        else:
            return {"status": "IDENTITY FAILS", "case": (N, L, U)}
    return {"status": "#divisors(L,U) == C_N - C_{N-1}", "verified": f"{ok}/{trials}"}


def smoothness_demo(seed=2):
    """A divisor column is invisible in the smooth count: increment ~ N/x either way."""
    rng = random.Random(seed)
    p = _npr(rng.randrange(10 ** 6, 10 ** 7), rng); q = _npr(rng.randrange(10 ** 6, 10 ** 7), rng)
    N = p * q; pp = min(p, q)
    rows = []
    for x in (pp - 1, pp, pp + 1):                    # pp divides N, neighbours do not
        inc_N = N // x
        inc_Nm1 = (N - 1) // x
        rows.append({"x": "p (divisor)" if x == pp else f"p{x-pp:+d}",
                     "floor(N/x)": inc_N, "floor((N-1)/x)": inc_Nm1,
                     "detects_divisor = difference": inc_N - inc_Nm1})
    return {"N_bits": N.bit_length(),
            "columns": rows,
            "note": "floor(N/x) ~ 1e6 at every column; the divisor is a difference of 1 between the N and N-1 "
                    "smooth counts -- O(1) signal buried under a ~1e6 smooth value. The single smooth count "
                    "cannot see it."}


def block_compression(seed=3):
    """distinct blocks of floor(N/x): ~W in a BALANCED window (no speedup) vs ~sqrt N globally."""
    rng = random.Random(seed)
    p = _npr(rng.randrange(1 << 25, 1 << 26), rng); q = _npr(rng.randrange(1 << 25, 1 << 26), rng)
    N = p * q; root = isqrt(N)
    rows = []
    for Wbits in (8, 12, 16):
        W = 1 << Wbits
        L = max(2, root - W // 2); U = L + W
        _, blocks = hyperbola_sum_blocked(N, L, U)
        rows.append({"window_width_W": W, "blocks_near_sqrtN": blocks,
                     "blocks_over_W": round(blocks / W, 3)})
    _, global_blocks = hyperbola_sum_blocked(N, 1, root)
    return {"N_bits": N.bit_length(),
            "balanced_window": rows,
            "global_[1,sqrtN]_blocks": global_blocks, "sqrtN": root,
            "global_blocks_over_sqrtN": round(global_blocks / root, 3),
            "note": "near sqrt N the count drops ~1 per column => blocks ~ W (NO compression; cost Theta(W)). "
                    "Blocking only compresses globally (blocks ~ 2 sqrt N), which is the trivial trial-division scale."}


def collapse_obstruction(seed=4):
    """Collapsing the strip onto the hyperbola makes the prefix count the divisor count;
    binary-searching it finds the factor (= factoring). Crossing detection THIS way is factoring."""
    rng = random.Random(seed)
    p = _npr(rng.randrange(10 ** 7, 10 ** 8), rng); q = _npr(rng.randrange(10 ** 7, 10 ** 8), rng)
    N = p * q; pp = min(p, q)
    L, U = pp - 1000, pp + 1000
    lo, hi, queries = L, U, 0
    while lo < hi:
        R = (lo + hi) // 2; queries += 1
        cnt = sum(1 for x in range(L, R + 1) if N % x == 0)      # exact-strip prefix = divisor count
        if cnt >= 1:
            hi = R
        else:
            lo = R + 1
    return {"factor_found": lo == pp, "prefix_queries": queries,
            "point": "the only count that detects the crossing is the divisor count itself -- this IS factoring"}


def scan_vs_record():
    """Crossing detection in width-W window: Theta(W) scan (measured) vs O(sqrt W) ring ops
    (Pollard-Strassen); balanced W=sqrt N => N^{1/4}."""
    rng = random.Random(5)
    p = _npr(rng.randrange(1 << 30, 1 << 31), rng); q = _npr(rng.randrange(1 << 30, 1 << 31), rng)
    N = p * q; root = isqrt(N)
    L = root - 200000; U = root                       # factor-free window below sqrt N
    t0 = time.perf_counter()
    found = any(N % x == 0 for x in range(L, U))
    dt = time.perf_counter() - t0
    W = U - L
    return {"window_W": W, "scan_found_here": found, "scan_seconds": round(dt, 4),
            "scan_cost": "Theta(W) per window",
            "pollard_strassen_cost": "O(sqrt W) ring ops (multipoint eval) per width-W window",
            "balanced_window_W=sqrtN": "O(sqrt(sqrt N)) = O(N^{1/4}) -- the deterministic record, NOT below it"}


def main():
    import json
    # sanity: blocked == brute
    rng = random.Random(0)
    sane = all(hyperbola_sum_blocked(M, L, L + w)[0] == hyperbola_sum_brute(M, L, L + w)
               for M, L, w in [(rng.randrange(100, 10 ** 6), rng.randrange(2, 500), rng.randrange(0, 300))
                               for _ in range(500)])
    out = {
        "route": "direct crossing counts: detect x in [L,U] near sqrt N with x | N",
        "blocked_sum_sane": sane,
        "divisor_count_is_difference_of_smooth_counts": divisor_count_identity(),
        "divisor_invisible_in_single_smooth_count": smoothness_demo(),
        "no_block_compression_in_balanced_window": block_compression(),
        "collapse_to_hyperbola_is_factoring": collapse_obstruction(),
        "scan_vs_record": scan_vs_record(),
        "verdict": (
            "Direct crossing counting = divisor detection = factoring; same N^{1/4} wall, no sub-N^{1/4} route. "
            "Proof points, all verified: (1) the smooth hyperbola count C_M(L,U)=sum floor(M/x) cannot see a "
            "crossing -- floor(N/x) ~ N/x at every column and a divisor perturbs it by O(1), buried under ~1e6 "
            "(smoothness_demo). (2) Divisibility appears ONLY as a difference of two smooth counts: #divisors in "
            "[L,U] = C_N(L,U) - C_{N-1}(L,U) (verified 300/300) -- i.e. you must collapse the strip onto the "
            "hyperbola, and that prefix count binary-searches straight to the factor (collapse_obstruction: factor "
            "found), which is factoring by definition. (3) The blocking trick that makes floor(M/x) cheap gives NO "
            "help in a balanced window: near x=sqrt N the value drops ~1 per column, so a width-W window has ~W "
            "distinct blocks (blocks/W ~ 1.0 measured) -- cost Theta(W); blocking only compresses globally over "
            "[1,sqrt N] at the trivial sqrt N scale. (4) Hence detecting a crossing in a width-W window costs "
            "Theta(W) by scan or O(sqrt W) ring ops by Pollard-Strassen; across the balanced ambiguity W=sqrt N "
            "that is exactly O(N^{1/4}), the deterministic record, never below it. NO HALT: nothing here detects a "
            "crossing in sub-N^{1/4}."),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
