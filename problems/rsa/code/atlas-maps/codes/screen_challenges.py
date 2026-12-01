"""Due-diligence weakness audit of every challenge code.

Runs factor_portfolio.weakness_scan on each RSA number with light, size-independent
budgets and records whether any structural weakness (small / close / smooth-p+-1 /
small-ECM / perfect-power factor) is found. A securely generated modulus fires none;
this confirms the official challenges carry no shortcut the bounded portfolio exploits,
and would immediately flag any code that did. Writes screen-results.json.
"""
from __future__ import annotations

import json
import os
import sys
from time import perf_counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from factor_portfolio import weakness_scan

# Light budgets: fast even at 2048 bits, yet catch any obvious structural weakness.
BUDGETS = dict(trial_bound=1_000_000, fermat_steps=20_000, pminus1_bound=5_000,
               pplus1_bound=2_000, ecm_b1=2_000, ecm_curves=8)


def main():
    codes = json.load(open(os.path.join(HERE, "challenge_codes.json")))["codes"]
    rows = []
    weak = 0
    t0 = perf_counter()
    for c in codes:
        scan = weakness_scan(int(c["N"]), **BUDGETS)
        rows.append({"name": c["name"], "bits": c["bits"], "status": c["status"],
                     "appears_weak": scan["appears_weak"],
                     "findings": [f["weakness"] for f in scan["findings"]],
                     "seconds": scan["seconds"]})
        weak += scan["appears_weak"]
        tag = "WEAK: " + ",".join(r for r in rows[-1]["findings"]) if scan["appears_weak"] else "no weakness"
        print(f"  {c['name']:<9} {c['bits']:>4}b  {scan['seconds']:5.2f}s  {tag}")
    out = {"schema": "challenge-screen/v1",
           "budgets": BUDGETS, "count": len(rows), "weak": weak,
           "elapsed_seconds": round(perf_counter() - t0, 2), "rows": rows}
    json.dump(out, open(os.path.join(HERE, "screen-results.json"), "w"), indent=1)
    print(f"\n{weak}/{len(rows)} challenge codes show a weakness at these budgets "
          f"(expected 0 for securely generated keys).")


if __name__ == "__main__":
    main()
