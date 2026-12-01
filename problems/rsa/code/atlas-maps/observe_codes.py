"""Observation sweep over the code bank: what the solver sees in the reals, the
mirrors, and the known-factor tests.

  * Real RSA challenges and their same-size mirrors: a light, size-independent
    weakness scan (factor_portfolio.weakness_scan) -- we never try to factor them
    (330-2048 bit balanced, far past the ~159-bit pure-Python ceiling); the only
    question answerable is "does any structural shortcut fire?"
  * Known-factor test codes: run solve() (the verified direct entry) with a short
    deadline and record what method cracked each, grouped by planted structure.

Writes codes/observation-results.json. Read-only w.r.t. the bank.
"""
import json
import os
import sys
from time import perf_counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from factor_portfolio import weakness_scan
from solve import solve

CODES = os.path.join(HERE, "codes")
SCAN_BUDGET = dict(trial_bound=1_000_000, fermat_steps=20_000, pminus1_bound=5_000,
                   pplus1_bound=2_000, ecm_b1=2_000, ecm_curves=8)


def screen(label, N):
    s = weakness_scan(int(N), **SCAN_BUDGET)
    return {"appears_weak": s["appears_weak"],
            "findings": [f["weakness"] for f in s["findings"]], "seconds": s["seconds"]}


def main():
    out = {"schema": "observation-results/v1", "scan_budget": SCAN_BUDGET}

    # --- reals ---------------------------------------------------------------
    ch = json.load(open(os.path.join(CODES, "challenge_codes.json")))["codes"]
    weak = 0
    rows = []
    for c in ch:
        r = screen(c["name"], c["N"])
        weak += r["appears_weak"]
        rows.append({"name": c["name"], "bits": c["bits"], "status": c["status"], **r})
    out["challenges"] = {"count": len(ch),
                         "solved": sum(c["status"] == "factored" for c in ch),
                         "open": sum(c["status"] != "factored" for c in ch),
                         "bit_range": [min(c["bits"] for c in ch), max(c["bits"] for c in ch)],
                         "weak": weak, "rows": rows}

    # --- mirrors -------------------------------------------------------------
    mir = json.load(open(os.path.join(CODES, "mirror_codes.json")))["mirrors"]
    mweak = mcount = 0
    for name, lst in mir.items():
        for m in lst:
            mcount += 1
            r = screen(name, m["N"])
            mweak += r["appears_weak"]
    out["mirrors"] = {"count": mcount, "weak": mweak}

    # --- test codes: solve() each --------------------------------------------
    tc = json.load(open(os.path.join(CODES, "test_codes.json")))["codes"]
    tnotes = {n["label"]: n for n in
              json.load(open(os.path.join(CODES, "test_notes.json")))["notes"]}
    trows = []
    for c in tc:
        N = int(c["N"])
        t0 = perf_counter()
        r = solve(N, deadline=perf_counter() + 8)
        dt = round(perf_counter() - t0, 3)
        status = r.get("status")
        correct = (status == "factored" and r.get("p") and r.get("q")
                   and int(r["p"]) * int(r["q"]) == N)
        trows.append({"label": c["label"], "bits": c["bits"],
                      "family": c.get("family"),
                      "solve_status": status, "solve_method": r.get("method"),
                      "solve_seconds": dt, "correct": bool(correct),
                      "portfolio_method": tnotes.get(c["label"], {}).get("default_method"),
                      "p_minus_1_rough_bits": tnotes.get(c["label"], {}).get("p_minus_1_rough_bits"),
                      "p_plus_1_rough_bits": tnotes.get(c["label"], {}).get("p_plus_1_rough_bits")})
    solved = sum(t["correct"] for t in trows)
    out["test_codes"] = {"count": len(tc), "solve_factored": solved, "rows": trows}

    json.dump(out, open(os.path.join(CODES, "observation-results.json"), "w"), indent=1)

    # --- print a digest ------------------------------------------------------
    print(f"REALS: {out['challenges']['count']} RSA challenges "
          f"({out['challenges']['solved']} solved / {out['challenges']['open']} open), "
          f"{out['challenges']['bit_range'][0]}-{out['challenges']['bit_range'][1]} bit, "
          f"weak={out['challenges']['weak']}")
    print(f"MIRRORS: {out['mirrors']['count']} same-size look-alikes, weak={out['mirrors']['weak']}")
    print(f"TEST CODES: {out['test_codes']['count']} known-factor, solve() cracked "
          f"{out['test_codes']['solve_factored']}")
    byfam = {}
    for t in trows:
        byfam.setdefault(t["family"], {"n": 0, "solved": 0, "methods": set()})
        byfam[t["family"]]["n"] += 1
        if t["correct"]:
            byfam[t["family"]]["solved"] += 1
            byfam[t["family"]]["methods"].add(t["solve_method"])
    print("  by family (solve() cracked / total : methods):")
    for fam, s in sorted(byfam.items()):
        print(f"    {fam:14s} {s['solved']:2d}/{s['n']:<2d}  {sorted(m for m in s['methods'] if m)}")


if __name__ == "__main__":
    main()
