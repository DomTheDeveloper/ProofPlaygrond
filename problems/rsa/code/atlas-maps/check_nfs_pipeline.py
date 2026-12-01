#!/usr/bin/env python3
"""Checks for nfs_pipeline.py (the combination schedule + CADO plan + batch model).

Correctness: the pipeline fully factors what it claims to (product of reported
primes equals N), recurses through mixed small/medium/prime-power inputs, flags a
too-hard balanced cofactor as nfs_required WITHOUT fabricating a split, and the
CADO plan / batch estimate report honest, self-consistent values.
"""
from __future__ import annotations

import random

import sympy

from nfs_pipeline import factor_pipeline, cado_nfs_plan, batch_factory_estimate, pretest_digits

FAILS = []


def check(name, cond, extra=""):
    print(("PASS " if cond else "FAIL ") + name + ((" " + extra) if extra else ""))
    if not cond:
        FAILS.append(name)


def _P(rng, bits):
    return int(sympy.nextprime(rng.randrange(1 << (bits - 1), 1 << bits)))


def check_pipeline():
    rng = random.Random(7)
    # mixed: tiny primes + prime power + two medium primes -> full factorization
    ok = True
    for desc, N in [
        ("tiny+medium", (2 ** 5) * 3 * 101 * _P(rng, 22) * _P(rng, 34)),
        ("prime power", (2 ** 3) * (_P(rng, 20) ** 2) * _P(rng, 30)),
        ("balanced 90b", _P(rng, 45) * _P(rng, 45)),
        ("single prime", _P(rng, 30)),
    ]:
        r = factor_pipeline(N, time_budget=40)
        prod = 1
        for p in r["prime_factors"]:
            prod *= p
        for m in r["nfs_required"]:
            prod *= m
        good = (prod == N) and r["verified_product"]
        allprime = all(sympy.isprime(p) for p in r["prime_factors"])
        ok &= good and allprime and r["complete"]
        if not (good and allprime and r["complete"]):
            check("pipeline fully factors %s" % desc, False,
                  "complete=%s verified=%s allprime=%s" % (r["complete"], good, allprime))
    check("pipeline fully factors mixed/power/balanced/prime inputs (verified products)", ok)


def check_nfs_required_is_honest():
    # A balanced semiprime well beyond the pure-Python sieve ceiling must be flagged
    # nfs_required (no fabricated split), and the product identity must still hold.
    rng = random.Random(1)
    N = _P(rng, 120) * _P(rng, 120)       # 240-bit balanced: beyond reach here
    r = factor_pipeline(N, time_budget=20)
    check("beyond-reach balanced N flagged nfs_required (no false split)",
          N in r["nfs_required"] and not r["complete"])
    check("nfs_required path still satisfies the product identity", r["verified_product"])


def check_plans():
    N = int(sympy.nextprime(1 << 414)) * int(sympy.nextprime(1 << 415))   # ~829-bit
    plan = cado_nfs_plan(N)
    check("cado plan: not runnable here, honest", plan["runnable_here"] is False)
    check("cado plan: digit count ~250 for 829-bit", 248 <= plan["n_digits"] <= 251,
          "got %d" % plan["n_digits"])

    # batch model: per-key factory cost < single-key cost, and cost rises with bits
    e512 = batch_factory_estimate(512, 50)
    e829 = batch_factory_estimate(829, 50)
    check("batch: factory per-key RAM cost below single-key",
          e512["ln_cost_factory_perkey_ram"] < e512["ln_cost_single_ram"])
    check("batch: AT per-key below AT single-key",
          e512["ln_cost_batch_perkey_AT"] < e512["ln_cost_single_AT"])
    check("batch: cost grows with bit size", e829["ln_cost_single_ram"] > e512["ln_cost_single_ram"])

    check("pretest sizing grows with input and is capped", pretest_digits(200) >= pretest_digits(80)
          and pretest_digits(4096) <= 60)


if __name__ == "__main__":
    check_pipeline()
    check_nfs_required_is_honest()
    check_plans()
    print("\nTOTAL FAILS:", len(FAILS), FAILS)
    raise SystemExit(1 if FAILS else 0)
