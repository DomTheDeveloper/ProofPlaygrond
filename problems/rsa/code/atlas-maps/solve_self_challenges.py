"""Run the self-challenge suite and record what cracks, in two sections.

Each factorization runs in a child process with a hard wall-clock timeout, so a
hopeless balanced modulus cannot hang the harness. STANDARD entries are attempted
up to a bit ceiling (above it they are recorded as the RSA wall, not attempted,
since the benchmark puts the pure-Python balanced ceiling near 160 bits); every
NON-STANDARD entry is attempted regardless of size, because its planted weakness
makes it cheap at any size.

Writes codes/self_challenge_results.json and prints a two-section summary.

    python3 solve_self_challenges.py                # run the suite
    python3 solve_self_challenges.py --one <N>      # child: factor one N (JSON)
"""
import json
import subprocess
import sys
import time

HERE = "/home/user/math/problems/rsa/code/atlas-maps"
sys.path.insert(0, HERE)

SUITE = HERE + "/codes/self_challenges.json"
RESULTS = HERE + "/codes/self_challenge_results.json"
STD_ATTEMPT_MAX_BITS = 160      # above this, standard = the RSA wall (not attempted)
STD_CAP = 240                   # wall-clock cap for an attempted standard entry
NONSTD_CAP = 200                # wall-clock cap for a non-standard entry


def _solve_child(N):
    from strategies import factor
    t = time.time()
    rep = factor(N)
    dt = time.time() - t
    out = {"complete": rep["complete"],
           "factors": [str(f) for f in rep["factors"]],
           "methods": [m.get("method") for m in rep["method_log"]
                       if m.get("method") not in ("prime", "trial", "power")],
           "seconds": round(dt, 3)}
    print(json.dumps(out))


def attempt(N, cap):
    """Factor N in a child process with a hard timeout. Returns a result dict."""
    t = time.time()
    try:
        proc = subprocess.run([sys.executable, __file__, "--one", str(N)],
                              capture_output=True, text=True, timeout=cap)
    except subprocess.TimeoutExpired:
        return {"cracked": False, "outcome": "timeout", "seconds": cap}
    dt = round(time.time() - t, 3)
    if proc.returncode != 0:
        return {"cracked": False, "outcome": "error", "seconds": dt,
                "stderr": proc.stderr.strip()[-200:]}
    r = json.loads(proc.stdout.strip().splitlines()[-1])
    return {"cracked": r["complete"], "outcome": "factored" if r["complete"] else "incomplete",
            "methods": r["methods"], "seconds": r["seconds"], "factors": r["factors"]}


def check(entry, res):
    if "factors" not in res:
        return res
    got = sorted(int(x) for x in res["factors"])
    want = sorted([int(entry["p"]), int(entry["q"])])
    res["correct"] = (got == want)
    return res


def run():
    doc = json.load(open(SUITE))
    out = {"schema": "self_challenge_results/v1",
           "suite_seed": doc.get("seed"),
           "std_attempt_max_bits": STD_ATTEMPT_MAX_BITS,
           "caps": {"standard": STD_CAP, "nonstandard": NONSTD_CAP},
           "standard": [], "nonstandard": []}

    print("=== STANDARD (perfectly done balanced RSA) ===")
    for c in doc["standard"]:
        base = {"label": c["label"], "bits": c["bits"], "family": c["family"]}
        if c["bits"] > STD_ATTEMPT_MAX_BITS:
            r = {**base, "cracked": False, "outcome": "wall_not_attempted",
                 "note": f"beyond the ~{STD_ATTEMPT_MAX_BITS}-bit pure-Python balanced "
                         "ceiling; this is the RSA security assumption"}
        else:
            res = check(c, attempt(int(c["N"]), STD_CAP))
            r = {**base, **res}
        out["standard"].append(r)
        print(f"  {r['label']:14s} {r['bits']:5d}b  {r['outcome']:18s}  "
              f"{r.get('seconds','-')}s  {r.get('methods','')}")

    print("=== NON-STANDARD (one planted weakness each) ===")
    for c in doc["nonstandard"]:
        res = check(c, attempt(int(c["N"]), NONSTD_CAP))
        r = {"label": c["label"], "bits": c["bits"], "family": c["family"], **res}
        out["nonstandard"].append(r)
        print(f"  {r['label']:22s} {r['bits']:5d}b  {r['outcome']:12s}  "
              f"{r.get('seconds','-')}s  via={r.get('methods','')}  correct={r.get('correct','-')}")

    # summary
    std_ok = [r for r in out["standard"] if r.get("cracked")]
    ns_ok = [r for r in out["nonstandard"] if r.get("cracked")]
    out["summary"] = {
        "standard_cracked": len(std_ok),
        "standard_total": len(out["standard"]),
        "standard_largest_cracked_bits": max((r["bits"] for r in std_ok), default=0),
        "nonstandard_cracked": len(ns_ok),
        "nonstandard_total": len(out["nonstandard"]),
        "nonstandard_largest_cracked_bits": max((r["bits"] for r in ns_ok), default=0),
    }
    with open(RESULTS, "w") as f:
        json.dump(out, f, indent=1)
    print("\nsummary:", json.dumps(out["summary"]))
    print("wrote", RESULTS)


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "--one":
        _solve_child(int(sys.argv[2]))
    else:
        run()
