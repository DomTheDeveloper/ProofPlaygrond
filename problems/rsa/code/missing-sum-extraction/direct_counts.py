"""Exact CRT cardinalities on the repository's public RSA challenge integers.

No CRT class list is built. The integer cardinality is exact; a translated-window
mean is labelled as such and is NOT the survivor count in the actual interval.
The optimized wheel is a finite, declared search, not a global optimum.
"""
from __future__ import annotations

import argparse
from bisect import bisect_right
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, log, log2, prod
from pathlib import Path
import platform
import resource
import sys
from time import perf_counter


RSA = Path(__file__).resolve().parents[2]
DEFAULT_OUT = RSA / "artifacts/missing-sum-extraction"


def primes_through(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p + 1)
    return tuple(p for p in range(3, limit + 1) if flags[p])


def odd_power_count(n, p, exponent):
    """Unit sum fiber modulo an odd prime power; Hittmeir v2, Thm 3.5."""
    if exponent < 1 or gcd(n, p) != 1:
        raise ValueError("positive exponent and unit N required")
    positive = pow(n % p, (p-1)//2, p) == 1
    count = (p + (1 if positive else -1)) // 2
    for e in range(1, exponent):
        count *= p
        if positive:
            count -= (1 << (e % 2)) * (p - 1)
    return count


def dyadic_count(n, exponent):
    """Exact number of x+N/x modulo 2^exponent for odd N."""
    if not n % 2 or exponent < 1:
        raise ValueError("odd N and positive exponent required")
    if exponent <= 2:
        return 1
    r = n % 8
    if r in (3, 7):
        return 1 << (exponent-3)
    if r == 5:
        return 2 if exponent <= 4 else 1 << (exponent-4)
    def unit_squares(e):
        return 1 if e <= 2 else 1 << (e-3)
    return 2 * (1 + sum(unit_squares(exponent-2*j)
                        for j in range(2, (exponent-1)//2+1)))


def independent_finite_checks():
    checked = 0
    for p, max_e in ((3, 5), (5, 4), (7, 3), (11, 2), (13, 2)):
        for e in range(1, max_e + 1):
            m = p**e
            units = [(x, pow(x, -1, m)) for x in range(1, m) if x % p]
            for n in range(1, m):
                if n % p:
                    actual = len({(x+n*inv) % m for x, inv in units})
                    assert actual == odd_power_count(n, p, e), (n, p, e)
                    checked += 1
    dyadic_checked = 0
    for e in range(1, 11):
        m = 1 << e
        units = [(x, pow(x, -1, m)) for x in range(1, m, 2)]
        for n in range(1, m, 2):
            actual = len({(x+n*inv) % m for x, inv in units})
            assert actual == dyadic_count(n, e), (n, e)
            dyadic_checked += 1
    return {"odd_prime_power_rows": checked, "dyadic_rows": dyadic_checked,
            "method": "direct independent enumeration of x+N*inverse(x)"}


def summary(n, width, modulus, classes, factors):
    # Exact ratios remain integers; the logarithms are display approximations.
    return {
        "modulus": str(modulus), "classes": str(classes),
        "factorization": [[p,e] for p,e in factors],
        "modulus_exceeds_width": modulus > width,
        "log2_modulus": log2(modulus), "log2_classes": log2(classes),
        "log2_sqrt_classes_memory_proxy_only": log2(classes)/2,
        "density_numerator": str(classes), "density_denominator": str(modulus),
        "translated_interval_mean_numerator": str(width*classes),
        "translated_interval_mean_denominator": str(modulus),
        "log2_translated_interval_mean": log2(width)+log2(classes)-log2(modulus),
        "interpretation": "Exact full-period cardinality; interval mean is over all translated intervals, not a measurement of this N-derived interval. No classes enumerated.",
    }


def count_target(n, primes):
    low, high = isqrt(4*n-1)+1, isqrt(9*n//2)
    width = high-low+1
    prefix_m, prefix_c = [1], [1]
    counts = {}
    for p in primes:
        d = gcd(n, p)
        if d != 1:
            raise ValueError(f"public target has factor {d}; stop and verify")
        counts[p] = odd_power_count(n, p, 1)
        prefix_m.append(prefix_m[-1]*p)
        prefix_c.append(prefix_c[-1]*counts[p])
        if prefix_m[-1] > width*4:
            break
    used = primes[:len(prefix_m)-1]
    models = {}
    for dyadic, name in ((0,"original_odd_prime_wall"), (2,"with_mod4")):
        seed = 1 << dyadic
        k = bisect_right(prefix_m, width//seed)
        factors = ([(2,dyadic)] if dyadic else []) + [(p,1) for p in used[:k]]
        models[name] = summary(n,width,seed*prefix_m[k],prefix_c[k],factors)
        models[name]["odd_prime_count"] = k
        models[name]["largest_prime"] = used[k-1]

    # Same stopping criterion, but prime-square screens rather than prime screens.
    m, c, factors = 4,1,[(2,2)]
    for p in used:
        m *= p*p
        c *= odd_power_count(n,p,2)
        factors.append((p,2))
        if m > width:
            break
    models["all_prime_squares_with_mod4"] = summary(n,width,m,c,factors)

    # Finite optimization: prefix of consecutive odd primes; powers on 2,3,5,7.
    # Every choice is derived only from N, the interval, and this declared grid.
    best = None
    attempts = 0
    for e2,e3,e5,e7 in product(range(2,17),range(1,7),range(1,5),range(1,3)):
        seed = (1 << e2)*3**(e3-1)*5**(e5-1)*7**(e7-1)
        k = max(3,bisect_right(prefix_m,width//seed))
        if k >= len(prefix_m):
            continue
        m = seed*prefix_m[k]
        c = dyadic_count(n,e2)*prefix_c[k]
        for p,e in ((3,e3),(5,e5),(7,e7)):
            c = c//counts[p]*odd_power_count(n,p,e)
        attempts += 1
        if best is None or (c,m) < best[:2]:
            best = (c,m,k,e2,e3,e5,e7)
    c,m,k,e2,e3,e5,e7 = best
    e_map={3:e3,5:e5,7:e7}
    factors=[(2,e2)] + [(p,e_map.get(p,1)) for p in used[:k]]
    assert prod(p**e for p,e in factors) == m > width
    assert dyadic_count(n,e2)*prod(odd_power_count(n,p,e) for p,e in factors[1:]) == c
    models["best_in_declared_prime_power_grid"] = summary(n,width,m,c,factors)
    models["best_in_declared_prime_power_grid"].update({
        "choices_evaluated": attempts, "odd_prime_count":k, "largest_prime":used[k-1],
        "grid": "2 exponent 2..16; 3 exponent 1..6; 5 exponent 1..4; 7 exponent 1..2; shortest consecutive odd-prime prefix with at least 3 primes and M>W",
        "global_optimality": False,
    })
    return {"N":str(n), "actual_bits":n.bit_length(), "sum_low":str(low),
            "sum_high":str(high), "width":str(width), "log2_width":log2(width),
            "interval_assumption":"q<p<=2q; no assumption is made that the challenge satisfies it",
            "models":models}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output",type=Path,default=DEFAULT_OUT)
    ap.add_argument("--inputs",type=Path,default=DEFAULT_OUT/"rsa-values.json")
    args=ap.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    t=perf_counter(); primes=primes_through(10000); build=perf_counter()-t
    t=perf_counter(); checks=independent_finite_checks(); check_seconds=perf_counter()-t
    data=json.loads(args.inputs.read_text())
    targets=[(key,int(value[0])) for key,value in data.items() if len(value)==1]
    targets.sort(key=lambda item:item[1].bit_length())
    rows=[]
    for name,n in targets:
        t=perf_counter(); row=count_target(n,primes); elapsed=perf_counter()-t
        row.update({"label":"RSA-"+name,"count_computation_seconds":elapsed})
        rows.append(row)
    result={
        "description":"Direct finite CRT class counts on the 28 open-labelled entries in the repository archive; not a current world-status claim or a factor search.",
        "source_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "input_sha256":sha256(args.inputs.read_bytes()).hexdigest(),
        "environment":{"python":sys.version,"platform":platform.platform()},
        "finite_checks":checks,"finite_check_seconds":check_seconds,
        "costs":{
            "model":"bit arithmetic; b=input bits, y=max sieve prime, k=number of selected primes, G=720 declared wheel choices",
            "T_build_seconds":build,
            "T_build":"O(y log log y) word operations for small prime sieve",
            "T_setup":"O(k*b^2 + k*log(y)^3) conservative schoolbook bound for public reductions, symbols and prefix products",
            "T_online":"O(G*(b^2+log(k))) conservative bound to evaluate compressed cardinalities, NOT enumerate classes",
            "T_verify":"O(k*b^2) arithmetic to recheck selected count products; independent finite checks separately timed",
            "S_index":"O(y+k*b) bits for sieve and per-input prefix integer arrays",
            "S_peak":"O(y+k*b) working bits plus stored output records and interpreter",
            "peak_process_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        },
        "rows":rows,
        "gnfs_leading_term_2048_log2":(64/9)**(1/3)*(2048*log(2))**(1/3)*log(2048*log(2))**(2/3)/log(2),
        "gnfs_label":"Leading-term heuristic asymptotic expression only; not a measured work factor/runtime and no GNFS run performed.",
        "references":["https://arxiv.org/html/2205.10074v2", "https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1993e/art.pdf"],
    }
    dest=args.output/"direct-counts.json"
    dest.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"output":str(dest),"targets":len(rows),"checks":checks,
                      "check_seconds":check_seconds,
                      "compute_seconds":sum(r["count_computation_seconds"] for r in rows),
                      "selected":[{"label":r["label"],"log2_width":r["log2_width"],
                                   "models":{k:v["log2_classes"] for k,v in r["models"].items()}}
                                  for r in rows if r["label"] in ("RSA-280","RSA-2048")]},indent=2))


if __name__=="__main__":
    main()
