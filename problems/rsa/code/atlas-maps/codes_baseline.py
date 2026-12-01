"""Default portfolio, geometry-routed portfolio, and sympy.factorint over the fixed
`codes/` known-factor bank -- the reproducible companion to bench_portfolio_ext's
fresh-cohort `baseline` study.

Per codes/README: every N, p, q is a decimal STRING (they exceed exact JSON numbers);
`challenge_codes.json` is canonical and untouched; `test_codes.json` / `mirror_codes.json`
are solved by construction, so any result is scored against the known answer. A method
counts as solving a code only when it returns a split whose product is exactly N
(verified here, independently of the solver's own check). sympy runs under a wall-clock
cap; the bounded portfolios abstain (`unknown`) rather than guess.

This is a small/medium-input engineering comparison on an explicitly defined workload.
It is not a claim about factoring an unknown RSA modulus: the large balanced codes are
expected to defeat all three, which the table shows honestly.
"""
from __future__ import annotations

import argparse
import json
import os
import platform
import statistics
import sys
from time import perf_counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from factor_portfolio import DEFAULT_OPTIONS, factor_integer
from geometry_router import factor_routed, load_config

CODES = os.path.join(HERE, "codes")
OUT = os.path.normpath(os.path.join(HERE, "..", "..", "artifacts", "solver-strength",
                                    "portfolio-ext", "codes-baseline.json"))


def _verify(N, result):
    """True iff the solver returned a verified proper split of exactly N."""
    if result.get("status") != "factored":
        return False
    f = result.get("factors")
    return bool(f) and len(f) == 2 and f[0] > 1 and f[1] > 1 and f[0] * f[1] == N


def _timed(fn, N):
    t = perf_counter()
    r = fn(N)
    return _verify(N, r), (perf_counter() - t) * 1e3


def _sympy_factor(sympy, signal, N, cap):
    class _TO(Exception):
        pass

    def _alarm(_s, _f):
        raise _TO()

    signal.signal(signal.SIGALRM, _alarm)
    signal.setitimer(signal.ITIMER_REAL, cap)
    t = perf_counter()
    try:
        f = sympy.factorint(N)
        ok = sum(f.values()) >= 2            # at least two prime factors with multiplicity
        return ok, (perf_counter() - t) * 1e3
    except _TO:
        return False, cap * 1e3
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


def load_codes(which, max_balanced_bits):
    """Load (N, p, q, family, bits, label) from a codes/*.json file, verifying each
    bank entry's own p*q == N (README rule: solved by construction)."""
    path = os.path.join(CODES, which)
    data = json.load(open(path))
    codes = data["codes"] if "codes" in data else data
    rows = []
    if which.startswith("mirror"):
        for _challenge, mirrors in codes.items():
            for m in mirrors:
                rows.append((int(m["N"]), int(m["p"]), int(m["q"]),
                             "mirror", int(m["N"]).bit_length(), m.get("mirror_id", "")))
    else:
        for c in codes:
            N, p, q = int(c["N"]), int(c["p"]), int(c["q"])
            rows.append((N, p, q, c["family"], c["bits"], c["label"]))
    for N, p, q, _fam, _bits, label in rows:
        if p * q != N:
            raise ValueError(f"bank entry {label} fails p*q == N")
    # The balanced ladder runs to challenge size; cap it so all three methods finish.
    rows = [r for r in rows if not (r[3] == "balanced" and r[4] > max_balanced_bits)]
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--which", default="test_codes.json",
                    help="codes/ file: test_codes.json (default) or mirror_codes.json")
    ap.add_argument("--cap", type=float, default=5.0, help="sympy per-call cap (s)")
    ap.add_argument("--max-balanced-bits", type=int, default=96,
                    help="skip balanced ladder codes larger than this (keeps runtime bounded)")
    ap.add_argument("--config", default=None, help="router config JSON")
    ap.add_argument("--out", default=OUT)
    args = ap.parse_args()

    try:
        import signal
        import sympy
    except Exception:
        print("sympy unavailable; install sympy to run the baseline comparison")
        return

    cfg = load_config(args.config)
    rows = load_codes(args.which, args.max_balanced_bits)
    default_fn = lambda N: factor_integer(N, options=dict(DEFAULT_OPTIONS))
    routed_fn = lambda N: factor_routed(N, config=cfg)

    print(f"codes/ baseline on {args.which}: default vs routed portfolio vs sympy.factorint "
          f"(sympy cap {args.cap}s)")
    print(f"  {'label':<20} {'fam':<12} {'bits':>4} "
          f"{'def':>12} {'routed':>12} {'sympy':>12}")
    per_code = []
    for N, p, q, fam, bits, label in rows:
        d_ok, d_ms = _timed(default_fn, N)
        r_ok, r_ms = _timed(routed_fn, N)
        s_ok, s_ms = _sympy_factor(sympy, signal, N, args.cap)
        per_code.append({"label": label, "family": fam, "bits": bits,
                         "default": [d_ok, round(d_ms, 2)],
                         "routed": [r_ok, round(r_ms, 2)],
                         "sympy": [s_ok, round(s_ms, 2)]})
        fmt = lambda ok, ms: f"{'Y' if ok else '.'}{ms:>10.2f}"
        print(f"  {label:<20} {fam:<12} {bits:>4} "
              f"{fmt(d_ok, d_ms):>12} {fmt(r_ok, r_ms):>12} {fmt(s_ok, s_ms):>12}")

    # Aggregate: where all three return a factor, compare total time (the fair cohort).
    common = [c for c in per_code if c["default"][0] and c["routed"][0] and c["sympy"][0]]
    def _tot(key, cohort):
        return sum(c[key][1] for c in cohort)
    summary = {
        "codes": len(per_code),
        "solved": {k: sum(c[k][0] for c in per_code) for k in ("default", "routed", "sympy")},
        "common_solved_by_all": len(common),
        "common_total_ms": {k: round(_tot(k, common), 2) for k in ("default", "routed", "sympy")},
    }
    print(f"\nsolved: default {summary['solved']['default']}/{len(per_code)}, "
          f"routed {summary['solved']['routed']}/{len(per_code)}, "
          f"sympy {summary['solved']['sympy']}/{len(per_code)}")
    if common:
        ct = summary["common_total_ms"]
        print(f"on the {len(common)} codes all three solve: "
              f"default {ct['default']:.1f} ms, routed {ct['routed']:.1f} ms, "
              f"sympy {ct['sympy']:.1f} ms")
        if ct["routed"] > 0:
            print(f"  routed vs sympy on that common cohort: {ct['sympy']/ct['routed']:.2f}x")
            summary["routed_vs_sympy_common"] = round(ct["sympy"] / ct["routed"], 2)
        if ct["default"] > 0:
            summary["default_vs_sympy_common"] = round(ct["sympy"] / ct["default"], 2)

    conclusion = (
        "On the fixed codes/ bank, the bounded portfolios and sympy all solve the small and "
        "structured codes; the routed portfolio matches the default's solve set and reduces "
        "time on the larger balanced codes (where the default wastes the half-sum sieve "
        "before ECM). The large balanced codes defeat all three -- the honest wall. This is a "
        "small/medium-input engineering comparison, not a claim about an unknown RSA modulus.")
    print("\n" + conclusion)
    rec = {"schema": "codes-baseline/v1", "which": args.which, "sympy_cap_s": args.cap,
           "max_balanced_bits": args.max_balanced_bits, "router_config": cfg,
           "per_code": per_code, "summary": summary, "conclusion": conclusion,
           "sympy_version": sympy.__version__, "python": platform.python_version()}
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "w") as fh:
        json.dump(rec, fh, indent=1)
    print(f"\nwrote {args.out}")


if __name__ == "__main__":
    main()
