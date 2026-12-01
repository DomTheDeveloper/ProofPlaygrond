"""Measure the atlas factorizer on challenges.txt.

Reads the challenge file, runs ``strategies.factor`` on each ``N`` under a wall
budget, and reports per-challenge timing, the winning method per split, the work
each sieve/search did, and correctness (product, primality, and agreement with
any ``expect=`` field). Prints a human table and, with ``--json``, the full
record for archiving next to the other atlas benchmarks.

    python bench_challenges.py                 # table to stdout
    python bench_challenges.py --json out.json # table + JSON record
    python bench_challenges.py --max-bits 128  # skip the largest inputs
"""
import argparse
import json
import platform
import resource
from collections import Counter, defaultdict
from math import prod
from pathlib import Path
from time import perf_counter

from strategies import factor, is_probable_prime, certainty


def parse_challenges(path):
    rows = []
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        n = int(parts[0])
        tag = parts[1] if len(parts) > 1 else "untagged"
        expect = None
        rest = parts[2:]
        if rest and rest[-1].startswith("expect="):
            expect = sorted(int(x) for x in rest[-1][len("expect="):].split("*"))
            rest = rest[:-1]
        rows.append({"N": n, "tag": tag, "desc": " ".join(rest), "expect": expect})
    return rows


def run_one(row, budgets):
    n = row["N"]
    start = perf_counter()
    report = factor(n, **budgets)
    elapsed = perf_counter() - start
    facs = [int(x) for x in report["factors"]]
    ok_product = prod(facs) == n if facs else n == 1
    ok_prime = all(is_probable_prime(f) for f in facs)
    ok_expect = (sorted(facs) == row["expect"]) if row["expect"] is not None else None
    methods = Counter(m["method"] for m in report["method_log"])
    # Aggregate the interesting counters from each split's stats.
    work = defaultdict(int)
    for entry in report["method_log"]:
        st = entry.get("stats") or {}
        for key in ("square_tests", "iterations", "k_scanned", "positions",
                    "survivors", "sieved_windows", "forward_steps", "multipliers_tried"):
            if key in st:
                work[key] += st[key]
    return {
        "N": str(n), "bits": n.bit_length(), "tag": row["tag"], "desc": row["desc"],
        "elapsed_s": elapsed, "factors": report["factors"], "complete": report["complete"],
        "verified": report["verified"], "ok_product": ok_product, "ok_prime": ok_prime,
        "ok_expect": ok_expect, "methods": dict(methods), "work": dict(work),
        "winning_methods": [m["method"] for m in report["method_log"]
                            if m["method"] not in ("trial", "prime", "power")],
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--challenges", default=str(Path(__file__).with_name("challenges.txt")))
    ap.add_argument("--json", type=Path, help="write the full JSON record here")
    ap.add_argument("--max-bits", type=int, default=None, help="skip inputs larger than this")
    ap.add_argument("--trial-bound", type=int, default=1 << 16)
    ap.add_argument("--fermat-steps", type=int, default=1 << 16)
    ap.add_argument("--rho-iters", type=int, default=1 << 24)
    ap.add_argument("--pm1-b1", type=int, default=1 << 17)
    ap.add_argument("--lehman-k", type=int, default=None)
    args = ap.parse_args()

    budgets = dict(trial_bound=args.trial_bound, fermat_steps=args.fermat_steps,
                   rho_iters=args.rho_iters, pm1_b1=args.pm1_b1, lehman_k=args.lehman_k)
    rows = parse_challenges(args.challenges)
    if args.max_bits is not None:
        rows = [r for r in rows if r["N"].bit_length() <= args.max_bits]

    results = []
    print(f"{'bits':>4} {'tag':<11} {'time(ms)':>9} {'ok':>3} {'method(s)':<22} work")
    print("-" * 92)
    for row in rows:
        res = run_one(row, budgets)
        results.append(res)
        status = "OK" if (res["ok_product"] and res["ok_prime"] and res["complete"]
                          and res["ok_expect"] in (True, None)) else "!!"
        work = " ".join(f"{k}={v}" for k, v in sorted(res["work"].items()) if v)
        methods = ",".join(res["winning_methods"]) or "(trivial)"
        print(f"{res['bits']:>4} {res['tag']:<11} {res['elapsed_s']*1e3:>9.2f} "
              f"{status:>3} {methods:<22} {work}")

    # category + overall summary
    by_tag = defaultdict(lambda: {"count": 0, "time": 0.0, "ok": 0})
    all_ok = True
    for r in results:
        g = by_tag[r["tag"]]
        g["count"] += 1
        g["time"] += r["elapsed_s"]
        good = (r["ok_product"] and r["ok_prime"] and r["complete"]
                and r["ok_expect"] in (True, None))
        g["ok"] += int(good)
        all_ok &= good
    print("\nby category:")
    for tag, g in sorted(by_tag.items()):
        print(f"  {tag:<12} solved {g['ok']}/{g['count']}   total {g['time']*1e3:8.1f} ms"
              f"   mean {g['time']/g['count']*1e3:7.1f} ms")
    total_time = sum(r["elapsed_s"] for r in results)
    solved = sum(1 for r in results if r["ok_product"] and r["ok_prime"] and r["complete"]
                 and r["ok_expect"] in (True, None))
    print(f"\nSOLVED {solved}/{len(results)} challenges in {total_time*1e3:.1f} ms total"
          f"   ({'ALL CORRECT' if all_ok else 'FAILURES PRESENT'})")

    record = {
        "challenges": Path(args.challenges).name, "budgets": budgets,
        "results": results, "solved": solved, "total": len(results),
        "all_correct": all_ok, "total_time_s": total_time,
        "hardware": {"cpu": next((s.split(":", 1)[1].strip()
                                  for s in Path("/proc/cpuinfo").read_text().splitlines()
                                  if s.startswith("model name")), "unknown"),
                     "python": platform.python_version(),
                     "peak_RSS_KiB": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss},
    }
    if args.json:
        args.json.write_text(json.dumps(record, indent=2))
        print(f"wrote {args.json}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
