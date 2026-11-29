"""After the public runs, audit both cohorts and trace the largest direct toy calculation."""
from collections import Counter
from decimal import Decimal, localcontext
import json
from math import isqrt
from pathlib import Path

from audit_readings import midpoint_decision
from characters import at_zero, jacobi, trial_midpoint
from dyadic import Fixed, beta

DATA = Path(__file__).resolve().parent / "data"


def load(name):
    return json.loads((DATA / (name + ".json")).read_text())


def check_groups():
    audit = {}
    seen = set()
    fixed = Fixed(800)
    b = beta(fixed, 1)
    one = fixed.constant(1)
    for cohort in ("holdout", "confirm"):
        prefix = "" if cohort == "holdout" else cohort + "-"
        products = load(cohort + "-products")
        answers = load(cohort + "-answers")
        windows = load(cohort + "-public-central-windows")
        twists = load(prefix + "public-twists")["case_to_discriminant"]
        rounded = load(prefix + "public-rounded-slopes")["certified_whole_number_readings"]
        certs = load(prefix + "public-coefficient")["certificates"]
        width_shift = fixed.bits - windows["scale_power"]
        counts, residue, outcome = Counter(), Counter(), Counter()
        for case, raw in products.items():
            n = int(raw)
            p, q = map(int, answers[case])
            assert p * q == n and p > q
            assert n.bit_length() == 2048 and p.bit_length() == q.bit_length() == 1024
            assert p not in seen and q not in seen
            seen.update((p, q))
            ep, eq = (1 if x % 4 == 1 else -1 for x in (p, q))
            residue["mixed" if ep != eq else ("both1" if ep == 1 else "both3")] += 1
            win = windows["records"][case]
            assert ep * eq == win["eta"]
            x = fixed.unit_power(p, 1)
            y = fixed.unit_power(q, 1)
            amp = fixed.multiply(b, fixed.add(x, y) if ep == eq else fixed.subtract(y, x))
            lo, hi = (int(z) << width_shift for z in win["absolute_deviation_ticks"])
            assert lo <= amp[0] <= amp[1] <= hi
            correction = fixed.unit_power(n, 1)
            center = fixed.multiply(b, fixed.add(one, correction) if ep == eq else fixed.subtract(one, correction))
            lo, hi = (int(z) << width_shift for z in win["baseline_ticks"])
            assert lo <= center[0] <= center[1] <= hi
            d = twists[case]
            assert jacobi(d, p) * jacobi(d, q) == jacobi(d, n) == -1
            if case in rounded:
                with localcontext() as ctx:
                    ctx.prec = 100
                    c = at_zero(d)
                    r = p if jacobi(d, p) == 1 else q
                    slope = Decimal(2*c.numerator) * Decimal(r).ln() / c.denominator
                    t = trial_midpoint(n)
                    high = Decimal(t).ln()
                    low = Decimal(n).ln() - high
                    for h, value in rounded[case].items():
                        assert round(slope * (1 << int(h))) == int(value)
                        outcome[midpoint_decision(Decimal(value), int(h), c, low, high)] += 1
                        counts[h] += 1
            if case in certs:
                with localcontext() as ctx:
                    ctx.prec = 100
                    value = 2 * Decimal(p).ln() * Decimal(q).ln()
                    cert = certs[case]
                    assert Decimal(cert["lower"]) <= value <= Decimal(cert["upper"])
                    assert Decimal(cert["maximum_absolute_error"]) < Decimal(2) ** -14
        assert set(outcome) == {"abstain"}
        audit[cohort] = {"cases": len(products), "residue_classes": dict(residue),
                         "public_slopes_verified_by_gain": dict(counts), "public_branch_results": dict(outcome),
                         "coefficient_certificates": len(certs), "central_windows_verified": len(windows["records"])}
    audit["total_distinct_factor_candidates"] = len(seen)
    return audit


def toy_trace():
    label = "new-88-01"
    n = int(load("small-inputs")[label])
    vals = load("window-blind")[label]["values"]
    p, q = int(vals[0]["p"]), int(vals[0]["q"])
    assert (p, q) == tuple(int(vals[1][k]) for k in ("p", "q")) and p*q == n
    lo = isqrt(n) + 1
    hi = (1 << ((n.bit_length() + 1)//2)) - 1
    initial = [lo, hi]
    steps = []
    while lo <= hi:
        t = (lo + hi)//2
        side = "left" if p < t else "right" if p > t else "equal"
        steps.append([t, side])
        if side == "equal":
            break
        if side == "left":
            hi = t - 1
        else:
            lo = t + 1
    assert steps[-1] == [p, "equal"]
    return {"N": str(n), "p": str(p), "q": str(q), "source": "replayed from direct L evaluation",
            "initial_interval": initial, "steps": steps}


if __name__ == "__main__":
    outcome = check_groups()
    outcome["largest_direct_example"] = toy_trace()
    (DATA / "both-cohort-verification.json").write_text(json.dumps(outcome, indent=2) + "\n")
    for k, v in outcome.items():
        print(k, v if k != "largest_direct_example" else [v["initial_interval"], v["steps"][:4], len(v["steps"])])
