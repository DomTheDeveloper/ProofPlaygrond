"""Decisive test for the RSA-280 "find the factor-bearing window from N alone" question.

Setting (the repo's real sawtooth sieve, power_fiber_search):
  * For N = p*q the PRODUCTIVE half-sum is a* = (p+q)/2, the unique position with
    a*^2 - N = ((p-q)/2)^2 a perfect square. It is always a residue-sieve survivor.
  * The sieve yields the N-only survivor positions (candidates) and groups them into
    width-W blocks ("windows"). decide() bisects to a*; that adaptive sawtooth is the
    existing ~N^{1/4} method and is NOT what is in question here.

The assessment's open question, made measurable: can a CHEAP, PUBLIC (N-only) rule
rank the survivors / blocks so the productive a* comes up unusually early -- a genuine
targeting advance -- or does a* sit essentially uniformly among the survivors, so the
only density win is skipping provably-empty windows (already implemented)?

We measure, per N, the productive survivor's rank under several N-only STATIC orders
and compare the expected "survivors visited before hitting a*" to the random baseline
(S+1)/2 and to the adaptive binary search's square-test count. A static rule that beats
random would be the sought advance; the honest null is that none does, because a* is the
scale-free (p+q)/2 the leakage/slope analyses already showed is N-unpredictable.
"""
import argparse
import json
import random
from math import isqrt

from power_fiber_search import default_fiber_index, public_bounds, setup, decide


def _is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1; s = 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _next_prime(n):
    n += 1
    if n <= 2:
        return 2
    if n % 2 == 0:
        n += 1
    while not _is_prime(n):
        n += 2
    return n


def sample_semiprimes(bits, count, seed):
    """Fresh, independent same-bit-band semiprimes (not designed to be productive)."""
    rng = random.Random(seed)
    out = []
    lo, hi = 1 << (bits - 1), (1 << bits) - 1
    while len(out) < count:
        p = _next_prime(rng.randrange(lo, hi))
        q = _next_prime(rng.randrange(lo, hi))
        if p == q or p > hi or q > hi:
            continue
        out.append((p * q, min(p, q), max(p, q)))
    return out


def _mean(xs):
    return sum(xs) / len(xs) if xs else 0.0


def _ks_uniform(us):
    """Kolmogorov-Smirnov distance of {u} from Uniform[0,1] (0 = perfectly uniform)."""
    if not us:
        return 0.0
    s = sorted(us)
    n = len(s)
    d = 0.0
    for i, u in enumerate(s):
        d = max(d, abs((i + 1) / n - u), abs(u - i / n))
    return d


def analyze(bits, count, seed, decide_subset=40):
    from time import perf_counter as clock
    shared = default_fiber_index()          # the frozen WIDE_PRIMES residue sieve
    lo, hi = 1 << (bits - 1), (1 << bits) - 1
    rows = sample_semiprimes(bits, count, seed)

    rules = ("ascending", "descending", "center_sqrtN")  # all O(1) via prefix ranks
    frac = {r: [] for r in rules}
    u_star = []            # midpoint-normalized rank of a* among survivors, in (0,1)
    survivor_counts = []
    sieve_density = []     # survivors / window positions (how much the sieve already prunes)
    build_ns = []
    bs_tests = []; bs_frac = []; bs_done = 0
    misses = 0; used = 0; decided = 0

    for idx, (N, q, p) in enumerate(rows):
        bounds = public_bounds(N, lo, hi)
        low_x, high_x, low_a, high_a = bounds
        t0 = clock()
        ranked = setup(N, bounds, shared, max_blocks=None)   # builds all blocks (the cost ceiling)
        build_ns.append(clock() - t0)
        if ranked is None or not ranked.survivor_count:
            continue
        astar = (p + q) // 2
        if not (low_a <= astar <= high_a):
            misses += 1
            continue
        S = ranked.survivor_count
        k_le = ranked.count_through(astar)          # # survivors <= a* (a* is one of them)
        if k_le == 0 or ranked.count_through(astar - 1) == k_le:  # a* not a survivor (shouldn't happen)
            misses += 1
            continue
        used += 1
        survivor_counts.append(S)
        window = high_a - low_a + 1
        sieve_density.append(S / window if window else 0.0)
        u_star.append((k_le - 0.5) / S)

        # static N-only orders -> cost-to-hit a* as a fraction of survivors (all O(1))
        frac["ascending"].append(k_le / S)
        frac["descending"].append((S - k_le + 1) / S)
        root = isqrt(N)                              # center at sqrt(N); a* >= sqrt(N)
        rad_lo = 2 * root - astar                     # survivors within |a-root| of root
        inside = k_le - ranked.count_through(rad_lo - 1)
        frac["center_sqrtN"].append(inside / S)

        # adaptive baseline: the existing sawtooth binary search (on a subset, capped)
        if idx < decide_subset:
            out = decide(N, lo, hi, bounds, ranked, max_squares=200000, trace=False)
            decided += 1
            if out["pair"] == (q, p):
                bs_done += 1
                bs_tests.append(out["square_tests"])
                bs_frac.append(out["square_tests"] / S if S else 0.0)

    ks = _ks_uniform(u_star)
    results = {
        "bits": bits, "requested": count, "scored": used, "skipped_misses": misses,
        "mean_survivors_per_N": round(_mean(survivor_counts), 1),
        "mean_sieve_density_survivors_per_window_pos": float(f"{_mean(sieve_density):.3e}"),
        "mean_build_ms_per_N": round(1000 * _mean(build_ns), 2),
        "productive_halfsum_rank": {
            "mean_normalized_rank_u*": round(_mean(u_star), 4),
            "ks_distance_from_uniform": round(ks, 4),
            "reading": ("~uniform: a* carries no N-only position info beyond 'it is a survivor', so every "
                        "static survivor/block order averages the random 0.5 cost-to-hit"
                        if ks < 0.15 else "non-uniform at this (small-S) scale -- see note"),
        },
        "static_rule_cost_to_hit_a*_fraction_of_survivors": {
            r: round(_mean(frac[r]), 4) for r in rules},
        "random_baseline_fraction": 0.5,
        "adaptive_binary_search": {
            "decided": decided, "recovered": bs_done,
            "mean_square_tests": round(_mean(bs_tests), 2),
            "mean_fraction_of_survivors": float(f"{_mean(bs_frac):.3e}"),
            "note": "the EXISTING sawtooth; adaptive (square-test feedback), not a static N-only ranking",
        },
    }
    best_static = min(results["static_rule_cost_to_hit_a*_fraction_of_survivors"].values())
    results["verdict"] = (
        f"best static N-only rule cost-to-hit = {best_static:.3f} of survivors vs random 0.5; a*'s rank "
        f"KS-from-uniform = {ks:.3f}. "
        + ("No cheap public pre-ranking front-loads the productive half-sum a*=(p+q)/2 -- it sits ~uniformly "
           "among the sieve survivors. Speed comes from the adaptive sawtooth, not a static window rank."
           if best_static > 0.42 and ks < 0.2 else
           "small-S regime (sieve nearly pins the factor); not representative of RSA-280 scale -- see report note."))
    return results


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bits", type=int, nargs="+", default=[24, 28, 32, 36, 40])
    ap.add_argument("--count", type=int, default=120)
    ap.add_argument("--seed", type=int, default=20261201)
    args = ap.parse_args()
    out = {"experiment": "window-rank: can an N-only rule put the productive half-sum a*=(p+q)/2 early?",
           "sieve": "power_fiber_search WIDE_PRIMES residue sieve, width 4096",
           "cohorts": [analyze(b, args.count, args.seed + b) for b in args.bits]}
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
