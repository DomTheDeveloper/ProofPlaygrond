from collections import Counter
from itertools import pairwise
import json
from math import gcd

from .data import primes_up_to, write_rows


def elementary_checks():
    limit = 5000
    primes = set(primes_up_to(limit))
    composites = [x for x in range(4, limit+1) if x not in primes]
    for a, b in pairwise(composites):
        assert b == a + (2 if a+1 in primes else 1)
    # Independent direct count, for every odd target and every listed width.
    for k in range(1, 9):
        m = 1 << k
        counts = Counter(a*b % m for a in range(1,m,2) for b in range(1,m,2))
        assert all(counts[n] == m//2 for n in range(1,m,2))
    assert 19*100+13 == 191*10+3
    assert [371//2, 185//2, 92-1, gcd(91,371)] == [185,92,91,7]
    return dict(composite_transitions_through_5000=len(composites)-1,
                exhaustive_odd_residue_widths=list(range(1,9)))


def make_report(pairs, panel, routes, out):
    lossless = [r for r in panel if r["lossless"]]
    grid = Counter((r["from_N_alone"], r["inversion"] == "fast") for r in lossless)
    by_formula = {r["formula"]:r for r in panel}
    checks = []

    def compare(claim, prior, measured, context="direct reproduction", equal=None):
        if equal is None:
            equal = prior == measured
        checks.append(dict(claim=claim, supplied=prior, measured=measured, agrees=equal, scope=context))

    compare("number of map pairs", 20095, len(pairs))
    replacement = "independently specified catalogue; historical rows unavailable"
    compare("lossless", 40, len(lossless), replacement)
    compare("lossy", 60, len(panel)-len(lossless), replacement)
    for flags, prior, title in [((False,True),20,"pair inputs, fast"), ((False,False),13,"pair inputs, other"),
                                ((True,False),7,"N alone, other"), ((True,True),0,"N alone, fast")]:
        compare(title, prior, grid[flags], replacement)
    for name, prior in [("phi(N)",91.89), ("sigma(N)",90.77), ("p^2+q^2",84.46),
                        ("round(p/q,6)",99.97), ("2^N mod N",98.12)]:
        compare(name+" unique (%)", prior, round(by_formula[name]["unique_pct"],2))
    compare("first 300: maximum distance to q", 5, routes["max_steps_q"])
    compare("first 300: maximum distance to p", 10, routes["max_steps_p"])
    compare("blind work exponent", 0.43, round(routes["work_exponent"],4),
            "all balanced inputs; individual unweighted OLS; dequeued vertices")
    for key, prior in [("small_pairs",1346),("q2",366),("q3",259),("q_ge_5",721)]:
        compare(key, prior, routes[key], "input classes through 5000")
    compare("q=2: halving attains optimum", 366, routes["q2_halving_optimal"])
    compare("q=3: halve, subtract, gcd attains optimum", 259, routes["q3_three_steps_optimal"])
    compare("q=2: every optimal word is halving", 366, routes["q2_only_halving"],
            "literal all-words interpretation; N=6 ties with the root move")
    compare("q=3: every optimal word is the specified three steps", 259, routes["q3_only_three_step_word"],
            "literal all-words interpretation; counts distinct operation words")
    compare("q>=5: every optimal word uses a named root", 721, routes["q_ge_5_all_anchor"],
            "root edge must output isqrt(N), isqrt(2N), or isqrt(isqrt(N))")
    peak = max(routes["balance_bins"], key=lambda row:row["mean_steps"])
    compare("peak mean depth: deficit interval (%)", "15-20", f"{peak['low_pct']}-{peak['high_pct']}",
            "five-percentage-point bins of 1-q/sqrt(N)")
    write_rows(out / "comparison.csv", checks)
    report = dict(map_pairs=len(pairs), catalogue_rows=len(panel), lossless=len(lossless),
                  lossy=len(panel)-len(lossless),
                  grid=dict(pair_fast=grid[False,True],pair_other=grid[False,False],
                            public_fast=grid[True,True],public_other=grid[True,False]),
                  graph=routes, elementary=elementary_checks())
    (out / "summary.json").write_text(json.dumps(report, indent=2, allow_nan=False)+"\n",encoding="utf-8")
    return report
