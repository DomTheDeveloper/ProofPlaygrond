"""Check the GMP-ECM escalation ladder: table sanity + a verified factor recovery."""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strategies as S
from ecm_schedule import GMP_ECM_LADDER, ecm_escalate


def main():
    fails = []

    def check(name, cond, info=""):
        print(("PASS" if cond else "FAIL"), name, info)
        if not cond:
            fails.append(name)

    # Table sanity: strictly increasing digits and B1, positive curve counts.
    digs = [d for d, _, _ in GMP_ECM_LADDER]
    b1s = [b for _, b, _ in GMP_ECM_LADDER]
    cs = [c for _, _, c in GMP_ECM_LADDER]
    check("ladder digits strictly increasing", digs == sorted(set(digs)))
    check("ladder B1 strictly increasing", b1s == sorted(set(b1s)))
    check("ladder curve counts positive & increasing", cs == sorted(set(cs)) and min(cs) > 0)
    check("ladder matches published B1 values",
          b1s == [11000, 50000, 250000, 1000000, 3000000, 11000000, 43000000])

    # Recover a ~20-digit factor through the ladder, verified by product.
    rng = random.Random("ecm-ladder-check")

    def rp(bits):
        while True:
            x = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if S.is_probable_prime(x):
                return x
    p = rp(66)               # ~20 digits: the first ladder level is sized for this
    q = rp(150)
    N = p * q
    factor, report = ecm_escalate(N, max_digits=25, curve_scale=1.0, time_budget=120, seed=1)
    ok = factor is not None and N % factor == 0 and factor in (p, q)
    check("ecm_escalate recovers a ~20-digit factor (verified)", ok,
          f"factor_bits={p.bit_length()} got={'hit' if factor else 'miss'} "
          f"level={report['levels'][-1] if report['levels'] else None} {report.get('seconds')}s")
    check("report is honest (factored or a recorded stop reason)",
          report["stopped"] in ("factored", "time_budget", "exhausted"))

    print(f"\nTOTAL FAILS: {len(fails)} {fails}")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
