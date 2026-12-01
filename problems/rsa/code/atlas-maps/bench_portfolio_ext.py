"""Measure the strengthened solver: the challenge sweep plus the five studies.

Studies (choose with subcommands, or 'all'):
  ablation    how many more fresh balanced semiprimes the new stages (ECM, p+1,
              p-1 stage two) solve versus the pre-extension default, per size,
              with per-method breakdown and time -- answers "additional solved per second".
  schedule    compares ECM (B1, curves) presets and rho restart splits on one cohort.
  qs          shows the quadratic-sieve backend splitting a balanced product the
              other default stages miss (strong mode / qs_max_bits).
  baseline    the new default versus sympy.factorint under the same wall-clock cap.
  challenges  runs solve() on every official RSA number: cheap public profile and a
              bounded (abstaining) factor attempt; confirms no false factor is ever returned.

Reproducible cohorts from --seed. Results go to artifacts/solver-strength/portfolio-ext/.
Standard library only (sympy used only by the optional baseline; NumPy only by qs).
"""
from __future__ import annotations

import argparse
import csv
import json
import os
import platform
import random
import statistics
from time import perf_counter

import factor_portfolio as fp
from factor_portfolio import DEFAULT_OPTIONS, factor_integer, is_probable_prime

HERE = os.path.dirname(os.path.abspath(__file__))
CHALLENGES = os.path.join(HERE, "codes", "challenge_codes.json")
DEFAULT_OUT = os.path.normpath(os.path.join(HERE, "..", "..", "artifacts",
                                            "solver-strength", "portfolio-ext"))

# The default as it stood before the complementary stages (ECM, p+1, p-1 stage two).
PRE_EXTENSION = dict(DEFAULT_OPTIONS, ecm_curves=0, pplus1_bound=0, pminus1_b2=0)


def _rng(*parts):
    """A reproducible RNG seeded from the parts (random.Random accepts a string)."""
    return random.Random("|".join(map(str, parts)))


def rand_prime(bits, rng):
    while True:
        x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if is_probable_prime(x):
            return x


def balanced_cohort(bits, count, rng):
    """`count` reproducible products of two independent primes of ~bits/2 each."""
    out = []
    half = bits // 2
    for _ in range(count):
        p = rand_prime(half, rng)
        q = rand_prime(bits - half, rng)
        while q == p:
            q = rand_prime(bits - half, rng)
        out.append(p * q)
    return out


def solve_one(n, options):
    t = perf_counter()
    res = factor_integer(n, options=options)
    return res["status"] == "factored", res["method"], perf_counter() - t


# --------------------------------------------------------------------------- #

def study_ablation(sizes, count, seed):
    print("ablation: pre-extension default vs new default (ECM + p+1 + p-1 stage two)")
    rows = []
    for bits in sizes:
        rng = _rng(seed, bits)          # same cohort for both configs
        cohort = balanced_cohort(bits, count, rng)
        pre = [solve_one(n, PRE_EXTENSION) for n in cohort]
        new = [solve_one(n, DEFAULT_OPTIONS) for n in cohort]
        methods = {}
        for ok, method, _ in new:
            if ok:
                methods[method] = methods.get(method, 0) + 1
        row = {
            "bits": bits, "count": count,
            "pre_solved": sum(ok for ok, _, _ in pre),
            "new_solved": sum(ok for ok, _, _ in new),
            "pre_median_s": round(statistics.median(s for _, _, s in pre), 4),
            "new_median_s": round(statistics.median(s for _, _, s in new), 4),
            "new_total_s": round(sum(s for _, _, s in new), 3),
            "new_methods": methods,
        }
        rows.append(row)
        extra = row["new_solved"] - row["pre_solved"]
        print(f"  {bits:>4}b: pre {row['pre_solved']:>2}/{count}  new {row['new_solved']:>2}/{count}"
              f"  (+{extra})  new median {row['new_median_s']*1000:6.1f} ms  methods {methods}")
    return rows


def study_schedule(bits, count, seed):
    print(f"schedule: ECM presets and rho splits on a {bits}-bit cohort ({count} inputs)")
    rng = _rng(seed, "sched", bits)
    cohort = balanced_cohort(bits, count, rng)
    configs = {
        "ecm_b1=2000x80": dict(DEFAULT_OPTIONS, ecm_b1=2000, ecm_curves=80),
        "ecm_b1=11000x30": dict(DEFAULT_OPTIONS, ecm_b1=11000, ecm_curves=30),
        "ecm_b1=50000x12": dict(DEFAULT_OPTIONS, ecm_b1=50000, ecm_curves=12),
        "rho=50kx4(default)": dict(DEFAULT_OPTIONS),
        "rho=200kx1": dict(DEFAULT_OPTIONS, rho_steps=200000, rho_restarts=1),
        "rho=25kx8": dict(DEFAULT_OPTIONS, rho_steps=25000, rho_restarts=8),
    }
    rows = []
    for name, opts in configs.items():
        res = [solve_one(n, opts) for n in cohort]
        solved = sum(ok for ok, _, _ in res)
        total = sum(s for _, _, s in res)
        rows.append({"config": name, "bits": bits, "solved": solved, "count": count,
                     "total_s": round(total, 3), "solved_per_s": round(solved / total, 3) if total else None})
        print(f"  {name:<20} {solved:>2}/{count}  {total:6.2f}s  {solved/total if total else 0:5.2f} solved/s")
    return rows


def study_qs(seed):
    print("qs: quadratic-sieve backend on a balanced product the default stages miss")
    rng = _rng(seed, "qs")
    rows = []
    for bits in (70, 80, 90):
        n = balanced_cohort(bits, 1, rng)[0]
        # default (no QS, modest ECM) vs default + QS enabled
        ok0, m0, s0 = solve_one(n, dict(DEFAULT_OPTIONS, ecm_curves=8))
        ok1, m1, s1 = solve_one(n, dict(DEFAULT_OPTIONS, ecm_curves=8, qs_max_bits=160))
        rows.append({"bits": n.bit_length(), "default_solved": ok0, "default_method": m0,
                     "default_s": round(s0, 3), "with_qs_solved": ok1, "with_qs_method": m1,
                     "with_qs_s": round(s1, 3)})
        print(f"  {n.bit_length():>3}b: default -> {m0 or 'abstain'} ({s0:.2f}s) ; "
              f"+QS -> {m1 or 'abstain'} ({s1:.2f}s)")
    return rows


def study_baseline(sizes, count, seed, cap):
    try:
        import signal
        import sympy
    except Exception:
        print("baseline: sympy unavailable; skipped")
        return {"skipped": "sympy unavailable"}
    print(f"baseline: new default vs sympy.factorint under a {cap}s cap")

    class _TO(Exception):
        pass

    def _alarm(signum, frame):
        raise _TO()

    def sympy_factor(n):
        signal.signal(signal.SIGALRM, _alarm)
        signal.setitimer(signal.ITIMER_REAL, cap)
        t = perf_counter()
        try:
            f = sympy.factorint(n)
            ok = sum(f.values()) >= 2
            return ok, perf_counter() - t
        except _TO:
            return False, cap
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)

    rows = []
    for bits in sizes:
        rng = _rng(seed, bits)           # identical cohort to the ablation
        cohort = balanced_cohort(bits, count, rng)
        ours = [solve_one(n, DEFAULT_OPTIONS) for n in cohort]
        theirs = [sympy_factor(n) for n in cohort]
        row = {"bits": bits, "count": count,
               "portfolio_solved": sum(ok for ok, _, _ in ours),
               "portfolio_total_s": round(sum(s for _, _, s in ours), 3),
               "sympy_solved": sum(ok for ok, _ in theirs),
               "sympy_total_s": round(sum(s for _, s in theirs), 3)}
        rows.append(row)
        print(f"  {bits:>4}b: portfolio {row['portfolio_solved']:>2}/{count} "
              f"({row['portfolio_total_s']:.2f}s)  sympy {row['sympy_solved']:>2}/{count} "
              f"({row['sympy_total_s']:.2f}s)")
    return rows


def study_challenges(max_bits, strength_seconds):
    from geniustree import solve
    print("challenges: public profile + bounded factor attempt on every RSA number")
    rows = []
    for c in json.load(open(CHALLENGES))["codes"]:
        name, digits, bits, status, N = c["name"], c["digits"], c["bits"], c["status"], int(c["N"])
        if max_bits and bits > max_bits:
            continue
        t = perf_counter()
        prof = solve(N, sieve_index_limit=0, minus3_blocks=0, two_square_steps=0,
                     include_catalog=False, factor_search=False)
        profile_s = perf_counter() - t
        promise = prof["crossings"]["under_distinct_odd_prime_promise"] or {}
        t = perf_counter()
        fr = factor_integer(N, options=dict(DEFAULT_OPTIONS))
        factor_s = perf_counter() - t
        rows.append({"name": name, "digits": digits, "bits": bits, "status": status,
                     "profile_s": round(profile_s, 4), "factor_attempt_s": round(factor_s, 3),
                     "engine_solved": fr["status"] == "factored",
                     "composite_certificate": prof["composite_certificate"],
                     "possible_sum_mod_8": promise.get("possible_sum_mod_8")})
        print(f"  {name:<9} {bits:>4}b  profile {profile_s*1000:6.1f} ms  "
              f"attempt {factor_s:5.2f}s -> {'SOLVED' if fr['status']=='factored' else 'abstain'}")
    solved = sum(r["engine_solved"] for r in rows)
    print(f"  engines solved {solved}/{len(rows)} official RSA numbers (expected 0)")
    return rows


# --------------------------------------------------------------------------- #

def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("study", nargs="?", default="all",
                    choices=["all", "ablation", "schedule", "qs", "baseline", "challenges"])
    ap.add_argument("--count", type=int, default=16, help="cohort size per group")
    ap.add_argument("--sizes", type=int, nargs="+", default=[32, 48, 64, 80, 96])
    ap.add_argument("--baseline-cap", type=float, default=5.0, help="sympy per-call cap (s)")
    ap.add_argument("--challenge-max-bits", type=int, default=0, help="limit challenge sweep")
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--out", default=DEFAULT_OUT)
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    results = {"environment": {"python": platform.python_version(),
                               "platform": platform.platform(), "seed": args.seed},
               "cohort_count": args.count, "sizes": args.sizes}

    def want(name):
        return args.study in ("all", name)

    if want("ablation"):
        results["ablation"] = study_ablation(args.sizes, args.count, args.seed)
        with open(os.path.join(args.out, "ablation.csv"), "w", newline="") as fh:
            w = csv.writer(fh)
            w.writerow(["bits", "count", "pre_solved", "new_solved", "pre_median_s", "new_median_s", "new_methods"])
            for r in results["ablation"]:
                w.writerow([r["bits"], r["count"], r["pre_solved"], r["new_solved"],
                            r["pre_median_s"], r["new_median_s"], json.dumps(r["new_methods"])])
    if want("schedule"):
        results["schedule"] = study_schedule(max(args.sizes) if args.sizes else 96, args.count, args.seed)
    if want("qs"):
        results["qs"] = study_qs(args.seed)
    if want("baseline"):
        results["baseline"] = study_baseline(args.sizes, args.count, args.seed, args.baseline_cap)
    if want("challenges"):
        results["challenges"] = study_challenges(args.challenge_max_bits, args.baseline_cap)

    with open(os.path.join(args.out, "results.json"), "w") as fh:
        json.dump(results, fh, indent=1)
    print(f"\nwrote {args.out}")


if __name__ == "__main__":
    main()
