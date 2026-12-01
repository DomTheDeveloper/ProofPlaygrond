"""The combination pipeline: how the engines actually fit together toward NFS.

Real factorizers (YAFU, CADO-NFS drivers, GMP-ECM scripts) are not single
algorithms -- they are a *schedule* that combines cheap structure-finders, an ECM
pretest sized to the input, a sub-exponential sieve, and finally the number field
sieve, each handed the cofactor the previous stage could not split.  This module
makes that schedule explicit and runnable with the engines in this tree, and marks
the two stages that this container cannot run (real GNFS) honestly rather than
faking them.

What combines, and where (grounded in the NFS-combinations research):

  1. Trial / p-1 / rho          -- strip tiny and smooth-(p-1) factors cheaply.
  2. ECM PRETEST (ecm_escalate) -- sized to a "t-level" by the input, this is the
     real ECM<->NFS combination at the PIPELINE level: pull out any factor small
     enough that ECM beats NFS, so NFS only ever runs on a hard balanced cofactor.
  3. Sieve (SIQS / MPQS)        -- sub-exponential L[1/2]; the workhorse up to the
     pure-Python ceiling (~160 bits here; ~100 digits in strong native code).
  4. NFS (GNFS via CADO-NFS)    -- L[1/3]; the only route to balanced RSA sizes.
     ECM also lives *inside* NFS as the cofactorization backend that splits the
     large-prime cofactors surviving the factor base (that is a second, internal
     ECM<->NFS combination; it is CADO's job, documented here, not reimplemented).

Honest scope: stages 1-3 run here and fully factor what pure Python can reach.
Stage 4 is orchestration only -- no GNFS is implemented in this repo and CADO-NFS
is not installed in this container; `cado_nfs_plan` returns the exact command and
requirements instead of a result.  Nothing here brings a balanced RSA modulus into
reach.  References: NFS-COMBINATIONS.md.
"""
from __future__ import annotations

import shutil
from math import gcd, isqrt, log
from time import perf_counter

from factor_portfolio import (is_probable_prime, perfect_power, pollard_pminus1,
                               brent_rho, lenstra_ecm)
from ecm_schedule import ecm_escalate


# --------------------------------------------------------------------------- #
# ECM pretest sizing: how many digits to pull before handing off to the sieve.
# --------------------------------------------------------------------------- #
def pretest_digits(nbits):
    """A sane ECM 't-level' (target factor digits) for an n-bit composite before
    switching to a sieve/NFS -- roughly a third of the smaller-factor digits, the
    standard 'spend ~1/3 of expected sieve time on ECM' rule of thumb."""
    half_digits = (nbits / 2) * log(2) / log(10)       # digits of a balanced factor
    return max(15, min(60, round(half_digits / 3 * 2)))


def _small_trial(n, bound=100000):
    """Strip prime factors below `bound`; return (factors, cofactor)."""
    factors = []
    for p in (2, 3, 5, 7, 11, 13):
        while n % p == 0:
            factors.append(p); n //= p
    p = 17
    while p <= bound and p * p <= n:
        if n % p == 0:
            while n % p == 0:
                factors.append(p); n //= p
        p += 2
    return factors, n


def _one_split(n, *, time_budget, verbose):
    """Find ONE nontrivial split of composite n by the combination schedule.
    Returns (factor, stage_name) or (None, last_stage_tried)."""
    t0 = perf_counter()
    # p-1 (smooth p-1)
    st = pollard_pminus1(n, 100000)
    if st["factors"]:
        return st["factors"][0], "pollard_pm1"
    # rho (small-ish factor)
    st = brent_rho(n, 200000, 6)
    if st["factors"]:
        return st["factors"][0], "rho"
    # ECM pretest, sized to the input
    td = pretest_digits(n.bit_length())
    left = None if time_budget is None else max(1.0, time_budget - (perf_counter() - t0))
    f, rep = ecm_escalate(n, max_digits=td, time_budget=left)
    if f:
        return f, "ecm_pretest(t%d)" % td
    # sieve: SIQS then MPQS, for cofactors in range
    if n.bit_length() <= 160:
        try:
            from siqs import siqs
            f, _ = siqs(n)
            if f and 1 < f < n:
                return f, "siqs"
        except Exception:
            pass
    if n.bit_length() <= 170:
        try:
            from mpqs import mpqs
            f, _ = mpqs(n)
            if f and 1 < f < n:
                return f, "mpqs"
        except Exception:
            pass
    return None, "nfs_required"


def factor_pipeline(n, *, time_budget=None, verbose=False):
    """Fully factor n by the combined schedule, recursing on cofactors.  Returns a
    dict: prime factors (with multiplicity), the stage that split each composite,
    and any residual composite that would require GNFS (stage 'nfs_required')."""
    n = int(n)
    out = {"n": n, "bits": n.bit_length(), "prime_factors": [], "stages": [],
           "nfs_required": [], "complete": False}
    if n < 2:
        return out
    factors, cof = _small_trial(n)
    for p in factors:
        out["prime_factors"].append(p)
    if factors:
        out["stages"].append({"stage": "trial", "removed": sorted(set(factors))})
    stack = [cof] if cof > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        pp = perfect_power(m)
        if pp:
            base, e = pp
            stack.extend([base] * e)
            out["stages"].append({"stage": "perfect_power", "n": m, "base_exp": [base, e]})
            continue
        if is_probable_prime(m):
            out["prime_factors"].append(m)
            continue
        f, stage = _one_split(m, time_budget=time_budget, verbose=verbose)
        if f is None:
            out["nfs_required"].append(m)
            out["stages"].append({"stage": "nfs_required", "n_bits": m.bit_length()})
            continue
        out["stages"].append({"stage": stage, "split_bits": m.bit_length(),
                              "factor_bits": f.bit_length()})
        stack.append(f)
        stack.append(m // f)
    out["prime_factors"].sort()
    prod = 1
    for p in out["prime_factors"]:
        prod *= p
    for m in out["nfs_required"]:
        prod *= m
    out["verified_product"] = (prod == n)
    out["complete"] = (not out["nfs_required"]) and prod == n
    return out


# --------------------------------------------------------------------------- #
# Stage 4 orchestration: GNFS via CADO-NFS (documented; not runnable here).
# --------------------------------------------------------------------------- #
def cado_nfs_plan(n):
    """Return a plan for factoring n with CADO-NFS: whether the binary is present,
    the exact command, and the honest cost estimate.  Does NOT run GNFS (not
    implemented here, and not installed in this container)."""
    exe = shutil.which("cado-nfs.py") or shutil.which("cado-nfs")
    digits = round(n.bit_length() * log(2) / log(10))
    # RSA-250 was 829 bits / 250 digits at ~2700 CPU core-years (2020, CADO-NFS).
    # Cost grows sub-exponentially; this is an order-of-magnitude anchor only.
    return {
        "n_bits": n.bit_length(), "n_digits": digits,
        "cado_installed": bool(exe), "cado_path": exe,
        "command": ("%s %d" % (exe, n)) if exe else "cado-nfs.py <N>   (install CADO-NFS first)",
        "runnable_here": False,
        "note": "GNFS is L[1/3,1.923]; it is the only route to balanced RSA sizes. "
                "This container has no NFS and (typically) no cado-nfs binary. "
                "ECM is used INSIDE CADO for cofactorization; run an ECM pretest "
                "(factor_pipeline) first so NFS only sees a hard balanced cofactor.",
        "reality_anchor": "RSA-250 (829-bit) ~2700 CPU core-years, 2020; "
                          "RSA-2048 remains out of classical reach.",
    }


# --------------------------------------------------------------------------- #
# Batch NFS / factorization factory: amortizing across a bank of same-size N.
# --------------------------------------------------------------------------- #
def _L(bits, c, a=1.0 / 3.0):
    """L_N[a,c] = exp(c (ln N)^a (ln ln N)^(1-a)); returned as a natural log (an
    exponent), since the absolute value overflows at RSA sizes."""
    lnN = bits * log(2)
    return c * (lnN ** a) * (log(lnN) ** (1 - a))


def batch_factory_estimate(bits, count):
    """Estimate the factorization-factory / batch-NFS amortization for `count`
    moduli of `bits` bits each (e.g. a bank of RSA challenges of one size).

    Reports log-cost exponents under two cost models, per the research:
      RAM / op-count:  single-key GNFS c=1.923 -> factory per-key c=1.639
                       (Coppersmith 1993), after a shared L[1/3] precomputation.
      Area-Time (AT):  single-key L^1.976 -> batch per-key L^1.704
                       (Bernstein-Lange 2014), the realistic hardware metric.
    Honest: the RAM-model factory gain largely evaporates in the AT model; batching
    has never been used at scale for RSA.  This is an amortization MODEL, not a
    claim that the bank is cheaply factorable."""
    return {
        "bits": bits, "count": count,
        "ln_cost_single_ram": round(_L(bits, 1.923), 2),
        "ln_cost_factory_perkey_ram": round(_L(bits, 1.639), 2),
        "ram_perkey_speedup_log": round(_L(bits, 1.923) - _L(bits, 1.639), 2),
        "ln_cost_single_AT": round(_L(bits, 1.976), 2),
        "ln_cost_batch_perkey_AT": round(_L(bits, 1.704), 2),
        "at_perkey_speedup_log": round(_L(bits, 1.976) - _L(bits, 1.704), 2),
        "caveat": "Factory needs count >> 1 same-size moduli and a huge shared "
                  "precomputation; the RAM-model win mostly cancels in the AT model; "
                  "no at-scale RSA deployment exists. MNFS lowers single-key c to 1.902.",
    }


if __name__ == "__main__":
    import argparse
    import json
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("N", type=int, nargs="?", help="factor N by the combined pipeline")
    ap.add_argument("--seconds", type=float, default=30.0)
    ap.add_argument("--cado-plan", action="store_true", help="show the CADO-NFS plan for N")
    ap.add_argument("--batch", nargs=2, type=int, metavar=("BITS", "COUNT"),
                    help="factory/batch estimate for COUNT moduli of BITS bits")
    args = ap.parse_args()
    if args.batch:
        print(json.dumps(batch_factory_estimate(*args.batch), indent=1))
    elif args.cado_plan and args.N:
        print(json.dumps(cado_nfs_plan(args.N), indent=1))
    elif args.N:
        print(json.dumps(factor_pipeline(args.N, time_budget=args.seconds), indent=1, default=str))
    else:
        ap.print_help()
